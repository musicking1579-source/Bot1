'use strict';
const http  = require('http');
const https = require('https');
const fs    = require('fs');
const path  = require('path');
const WebSocket = require('ws');

const PORT       = parseInt(process.env.PORT) || 8080;
const STATE_FILE = path.join('/tmp', 'bot1_state.json');
const INIT_EQ    = 10000;

/* ═══════════════════════════════════════════════════════
   HTML UI
═══════════════════════════════════════════════════════ */
let HTML = '<h1>Loading...</h1>';
try { HTML = fs.readFileSync(path.join(__dirname, 'index.html')); } catch(e) {}

/* ═══════════════════════════════════════════════════════
   MATH
═══════════════════════════════════════════════════════ */
const ema = (d,p) => {
  const k=2/(p+1);
  return d.reduce((a,v,i)=>{ a.push(i===0?v:v*k+a[i-1]*(1-k)); return a; },[]);
};
const sma = (d,p) => d.map((_,i)=>{
  const s=d.slice(Math.max(0,i-p+1),i+1);
  return s.reduce((a,b)=>a+b,0)/s.length;
});
const stdv = (d,p) => {
  const s=d.slice(-p), m=s.reduce((a,b)=>a+b,0)/s.length;
  return Math.sqrt(s.reduce((a,b)=>a+(b-m)**2,0)/s.length)||0.0001;
};
const rsiOf = (d,p=14) => {
  if(d.length<p+1) return 50;
  let g=0,l=0;
  for(let i=1;i<=p;i++){const x=d[i]-d[i-1];x>0?g+=x:l-=x;}
  let ag=g/p,al=l/p;
  for(let i=p+1;i<d.length;i++){
    const x=d[i]-d[i-1];
    ag=(ag*(p-1)+Math.max(x,0))/p;
    al=(al*(p-1)+Math.max(-x,0))/p;
  }
  return al===0?100:100-100/(1+ag/al);
};
const atrArr = (hi,lo,cl,p=14) => {
  const tr=cl.map((_,i)=>i===0?hi[i]-lo[i]:
    Math.max(hi[i]-lo[i],Math.abs(hi[i]-cl[i-1]),Math.abs(lo[i]-cl[i-1])));
  return sma(tr,p);
};

/* ═══════════════════════════════════════════════════════
   INDICATORS
═══════════════════════════════════════════════════════ */
function iEMA(cl){
  if(cl.length<55) return null;
  const e21=ema(cl,21),e55=ema(cl,55);
  const e200=cl.length>=200?ema(cl,200):null;
  const L=cl.length-1;
  return {
    e21:e21[L],e55:e55[L],e200:e200?e200[L]:null,
    bullStack:e21[L]>e55[L], bearStack:e21[L]<e55[L],
    aboveE200:e200?cl[L]>e200[L]:null,
    belowE200:e200?cl[L]<e200[L]:null,
    slope21:(e21[L]-e21[L-3])/e21[L]*100,
  };
}
function iST(hi,lo,cl,p=10,m=3){
  if(cl.length<p+5) return null;
  const atr=atrArr(hi,lo,cl,p);
  const hl2=cl.map((_,i)=>(hi[i]+lo[i])/2);
  const fU=hl2.map((v,i)=>v+m*atr[i]);
  const fL=hl2.map((v,i)=>v-m*atr[i]);
  for(let i=1;i<cl.length;i++){
    fU[i]=fU[i]<fU[i-1]||cl[i-1]>fU[i-1]?fU[i]:fU[i-1];
    fL[i]=fL[i]>fL[i-1]||cl[i-1]<fL[i-1]?fL[i]:fL[i-1];
  }
  const dirs=new Array(cl.length).fill(1);
  for(let i=p;i<cl.length;i++)
    dirs[i]=dirs[i-1]===1?(cl[i]<fL[i]?-1:1):(cl[i]>fU[i]?1:-1);
  const L=cl.length-1;
  return {
    bull:dirs[L]===1, bear:dirs[L]===-1,
    flipUp:dirs[L]===1&&dirs[L-1]===-1,
    flipDown:dirs[L]===-1&&dirs[L-1]===1,
  };
}
function iWT(cl,n1=10,n2=21){
  if(cl.length<n2+10) return null;
  const esa=ema(cl,n1),d=cl.map((c,i)=>Math.abs(c-esa[i])),de=ema(d,n1);
  const ci=cl.map((c,i)=>(c-esa[i])/(0.015*(de[i]||1e-9)));
  const wt1=ema(ci,n2),wt2=sma(wt1,4),L=wt1.length-1;
  const fB=wt1[L]>wt2[L]&&wt1[L-1]<=wt2[L-1];
  const fS=wt1[L]<wt2[L]&&wt1[L-1]>=wt2[L-1];
  const rB=fB||(wt1[L-1]>wt2[L-1]&&wt1[L-2]<=wt2[L-2])||(wt1[L-2]>wt2[L-2]&&wt1[L-3]<=wt2[L-3])||(wt1[L-3]>wt2[L-3]&&wt1[L-4]<=wt2[L-4]);
  const rS=fS||(wt1[L-1]<wt2[L-1]&&wt1[L-2]>=wt2[L-2])||(wt1[L-2]<wt2[L-2]&&wt1[L-3]>=wt2[L-3])||(wt1[L-3]<wt2[L-3]&&wt1[L-4]>=wt2[L-4]);
  return {
    wt1:wt1[L],wt2:wt2[L],
    freshBull:fB,freshBear:fS,recBull:rB,recBear:rS,
    bullMom:wt1[L]>wt2[L],bearMom:wt1[L]<wt2[L],
    os:wt1[L]<-53,os2:wt1[L]<-75,ob:wt1[L]>53,ob2:wt1[L]>75,
    goldBull:rB&&wt1[L]<-40,goldBear:rS&&wt1[L]>40,
  };
}
function iRSI(cl){
  const r14=rsiOf(cl,14),rP=cl.length>20?rsiOf(cl.slice(0,-3),14):r14;
  return {r14,rising:r14>rP,falling:r14<rP,
    os:r14<35,ob:r14>65,deepOs:r14<25,deepOb:r14>75,
    okLong:r14>=35&&r14<=68,okShort:r14<=65&&r14>=32};
}
function iATR(hi,lo,cl,p=14){
  if(cl.length<p+2) return null;
  const a=atrArr(hi,lo,cl,p);
  return {atr:a[a.length-1]};
}
function iBB(cl,p=20){
  if(cl.length<p+2) return null;
  const basis=sma(cl,p),L=cl.length-1,dev=stdv(cl,p);
  const upper=basis[L]+2*dev,lower=basis[L]-2*dev;
  const bw=(upper-lower)/basis[L]*100,pctB=(cl[L]-lower)/(upper-lower||1);
  return {upper,lower,bw,pctB,
    nearLower:pctB<0.25,nearUpper:pctB>0.75,
    atLower:pctB<0.1,atUpper:pctB>0.9,squeezed:bw<1.0};
}
function iSQZ(hi,lo,cl,len=20){
  if(cl.length<len+8) return null;
  const basis=sma(cl,len),dev=cl.map((_,i)=>stdv(cl.slice(0,i+1),Math.min(i+1,len)));
  const bbU=basis.map((b,i)=>b+2*dev[i]),bbL=basis.map((b,i)=>b-2*dev[i]);
  const atr=atrArr(hi,lo,cl,len),kcM=sma(cl,len);
  const kcU=kcM.map((m,i)=>m+1.5*atr[i]),kcL=kcM.map((m,i)=>m-1.5*atr[i]);
  const L=cl.length-1;
  const sqzOn=bbU[L]<kcU[L]&&bbL[L]>kcL[L];
  const sqzOff=!sqzOn&&bbU[L-1]<kcU[L-1];
  const mom=cl.map((c,i)=>{
    if(i<len-1) return 0;
    const hh=Math.max(...hi.slice(Math.max(0,i-len+1),i+1));
    const ll=Math.min(...lo.slice(Math.max(0,i-len+1),i+1));
    return c-(hh+ll+kcM[i]*2)/4;
  });
  const mE=ema(mom,3);
  return {sqzOn,sqzOff,mom:mE[L],rising:mE[L]>mE[L-1],
    bullFire:sqzOff&&mE[L]>0,bearFire:sqzOff&&mE[L]<0};
}
function iVWAP(hi,lo,cl){
  if(cl.length<20) return null;
  const n=Math.min(cl.length,80);
  const hs=hi.slice(-n),ls=lo.slice(-n),cs=cl.slice(-n);
  let cpv=0,cv=0;
  for(let i=0;i<n;i++){const tp=(hs[i]+ls[i]+cs[i])/3,v=Math.max(hs[i]-ls[i],0.0001);cpv+=tp*v;cv+=v;}
  const vwap=cpv/cv,price=cs[cs.length-1];
  return {vwap,bull:price>vwap,bear:price<vwap};
}

/* ═══════════════════════════════════════════════════════
   SIGNAL ENGINE
   EXIT: требва SuperTrend флип + WT потвърждение
         (не само едно от двете)
   ENTRY: score >= 5 с тренд + моментум потвърждение
═══════════════════════════════════════════════════════ */
function computeSignal(hi,lo,cl,openPos){
  if(cl.length<65) return {action:null,ls:0,ss:0,reason:'Loading'};
  const E=iEMA(cl),S=iST(hi,lo,cl),W=iWT(cl);
  const R=iRSI(cl),A=iATR(hi,lo,cl),B=iBB(cl);
  const Q=iSQZ(hi,lo,cl),V=iVWAP(hi,lo,cl);
  if(!E||!S||!R||!A) return {action:null,ls:0,ss:0,reason:'Calc'};

  const L10=cl.length-1;
  const pUp=cl.length>=11&&cl[L10]>cl[L10-10]*1.003;
  const pDn=cl.length>=11&&cl[L10]<cl[L10-10]*0.997;

  /* ── EXIT (по-строги условия — изисква ДВЕТЕ) ─── */
  if(openPos){
    const d=openPos.dir;
    const tIL=E.bullStack&&S.bull;  // trend intact long
    const tIS=E.bearStack&&S.bear;  // trend intact short

    // Затваря само ако SuperTrend флипне (силен сигнал)
    if(d==='LONG' &&S.flipDown) return {action:'CLOSE',reason:'ST flip DOWN'};
    if(d==='SHORT'&&S.flipUp)   return {action:'CLOSE',reason:'ST flip UP'};

    // WT кросов + RSI потвърждение + тренд вече не е интактен
    if(d==='LONG' &&W&&W.freshBear&&R.r14>60&&!tIL) return {action:'CLOSE',reason:'WT bear + no trend'};
    if(d==='SHORT'&&W&&W.freshBull&&R.r14<40&&!tIS) return {action:'CLOSE',reason:'WT bull + no trend'};

    // Много дълбок RSI + WT обрат + без тренд (не само RSI)
    if(d==='LONG' &&R.deepOb&&W&&W.bearMom&&S.bear)  return {action:'CLOSE',reason:'RSI OB + ST bear'};
    if(d==='SHORT'&&R.deepOs&&W&&W.bullMom&&S.bull)   return {action:'CLOSE',reason:'RSI OS + ST bull'};

    return {action:null,reason:'HOLD '+d,ls:0,ss:0};
  }

  /* ── SCORE ─────────────────────────────────────── */
  let ls=0,ss=0,lR=[],sR=[];

  // Trend layer
  if(E.bullStack){ls+=2.5;lR.push('EMA^');}else{ss+=0.5;}
  if(E.bearStack){ss+=2.5;sR.push('EMAv');}else{ls+=0.5;}
  if(E.aboveE200===true) {ls+=1.5;lR.push('E200^');}
  if(E.belowE200===true) {ss+=1.5;sR.push('E200v');}
  if(E.slope21>0.02)ls+=0.5; else if(E.slope21<-0.02)ss+=0.5;
  if(S.bull){ls+=2.5;lR.push('ST^');} if(S.bear){ss+=2.5;sR.push('STv');}
  if(S.flipUp){ls+=2;lR.push('ST-flip^');} if(S.flipDown){ss+=2;sR.push('ST-flipv');}
  if(V&&V.bull){ls+=1;lR.push('VWAP^');} if(V&&V.bear){ss+=1;sR.push('VWAPv');}

  // Momentum layer
  if(W){
    if(W.goldBull){ls+=5;lR.push('WT-Gold^');}
    else if(W.freshBull){ls+=3;lR.push('WT^');}
    else if(W.recBull){ls+=2;lR.push('WT^~');}
    if(W.goldBear){ss+=5;sR.push('WT-Goldv');}
    else if(W.freshBear){ss+=3;sR.push('WTv');}
    else if(W.recBear){ss+=2;sR.push('WTv~');}
    if(W.bullMom)ls+=1; if(W.bearMom)ss+=1;
    if(W.os2){ls+=1.5;lR.push('VOS');} if(W.ob2){ss+=1.5;sR.push('VOB');}
  }
  if(Q){
    if(Q.bullFire){ls+=2;lR.push('SQZ^');} if(Q.bearFire){ss+=2;sR.push('SQZv');}
  }

  // Confirmation layer
  const cL=(E.bullStack?1:0)+(S.bull?1:0)+(W?(W.bullMom?1:0):1);
  const cS=(E.bearStack?1:0)+(S.bear?1:0)+(W?(W.bearMom?1:0):1);
  const tSL=cL>=2,tSS=cS>=2;
  if(tSL){ls+=2;lR.push('Trend^');} if(tSS){ss+=2;sR.push('Trendv');}
  if(R.okLong&&R.rising){ls+=2;lR.push('RSI^');}
  else if(tSL&&R.r14>=50){ls+=1.5;lR.push('RSIt^');}
  else if(R.r14>50)ls+=0.5;
  if(R.okShort&&R.falling){ss+=2;sR.push('RSIv');}
  else if(tSS&&R.r14<=50){ss+=1.5;sR.push('RSItv');}
  else if(R.r14<50)ss+=0.5;
  if(R.deepOs&&W&&W.bullMom){ls+=1.5;lR.push('OS');}
  if(R.deepOb&&W&&W.bearMom){ss+=1.5;sR.push('OB');}
  if(B&&B.nearLower&&!B.squeezed){ls+=1;lR.push('BBL');}
  if(B&&B.nearUpper&&!B.squeezed){ss+=1;sR.push('BBU');}
  if(tSL&&B&&B.atUpper)ls+=1; if(tSS&&B&&B.atLower)ss+=1;
  if(pUp){ls+=2;lR.push('P10^');} if(pDn){ss+=2;sR.push('P10v');}

  // Gates
  const lRSI=tSL?R.r14<90:R.r14<78;
  const lBB =tSL?true:!(B&&B.atUpper);
  const sRSI=tSS?R.r14>10:R.r14>22;
  const sBB =tSS?true:!(B&&B.atLower);
  const lT=E.bullStack||S.bull;
  const lM=W?(W.recBull||W.goldBull||W.os2||W.bullMom||pUp):(Q?(Q.bullFire||pUp):pUp);
  const sT=E.bearStack||S.bear;
  const sM=W?(W.recBear||W.goldBear||W.ob2||W.bearMom||pDn):(Q?(Q.bearFire||pDn):pDn);

  // Cooldown: не влизаме ако излязохме преди по-малко от 5 свещи
  const recentClose=openPos===null&&state.lastClosedBar&&(cl.length-state.lastClosedBar)<5;
  if(recentClose) return {action:null,reason:'Cooldown ('+( cl.length-state.lastClosedBar)+' bars)',ls,ss};

  if(ls>=5&&lT&&lM&&lRSI&&lBB&&ls>ss) return {action:'OPEN_LONG', reason:lR.join('+'),strength:Math.min(Math.round(ls/2),6),ls,ss};
  if(ss>=5&&sT&&sM&&sRSI&&sBB&&ss>ls) return {action:'OPEN_SHORT',reason:sR.join('+'),strength:Math.min(Math.round(ss/2),6),ls,ss};
  return {action:null,reason:'L:'+ls.toFixed(1)+' S:'+ss.toFixed(1),ls,ss};
}

/* ═══════════════════════════════════════════════════════
   STATE — persisted to disk every 5s
═══════════════════════════════════════════════════════ */
const state = {
  running:false, pair:'BTC', tf:'1h',
  leverage:5, capitalPct:20, riskPct:2, tpPct:50,
  equity:INIT_EQ, position:null, trailMile:0,
  lastClosedBar:null,
  stats:{wins:0,losses:0,pnl:0,trades:0},
  trades:[], log:[], candles:[], price:0, connected:false, signal:null,
};

function addLog(msg,type='info'){
  const ts=new Date().toLocaleTimeString('bg-BG');
  state.log.unshift({msg,type,ts});
  if(state.log.length>120) state.log.pop();
  console.log('['+type.toUpperCase()+'] '+msg);
}

function saveState(){
  try{
    fs.writeFileSync(STATE_FILE,JSON.stringify({
      running:state.running, pair:state.pair, tf:state.tf,
      leverage:state.leverage, capitalPct:state.capitalPct,
      riskPct:state.riskPct, tpPct:state.tpPct,
      equity:state.equity, position:state.position, trailMile:state.trailMile,
      lastClosedBar:state.lastClosedBar,
      stats:state.stats, trades:state.trades.slice(0,100),
    }));
  }catch(e){console.error('saveState:',e.message);}
}
setInterval(saveState,5000);

function loadState(){
  try{
    if(!fs.existsSync(STATE_FILE)) return false;
    const s=JSON.parse(fs.readFileSync(STATE_FILE,'utf8'));
    ['pair','tf','leverage','capitalPct','riskPct','tpPct','equity',
     'position','trailMile','lastClosedBar','stats','trades'].forEach(k=>{
      if(s[k]!==undefined) state[k]=s[k];
    });
    addLog('State restored: equity='+state.equity.toFixed(2)+(state.position?' pos='+state.position.dir:''),'info');
    return !!s.running;
  }catch(e){console.error('loadState:',e.message);return false;}
}

/* ═══════════════════════════════════════════════════════
   HYPERLIQUID
═══════════════════════════════════════════════════════ */
const HL_REST='https://api.hyperliquid.xyz/info';
const HL_WS  ='wss://api.hyperliquid.xyz/ws';

function hlGet(bodyObj){
  return new Promise((resolve,reject)=>{
    const b=JSON.stringify(bodyObj);
    const opts={hostname:'api.hyperliquid.xyz',path:'/info',method:'POST',
      headers:{'Content-Type':'application/json','Content-Length':Buffer.byteLength(b)}};
    const req=https.request(opts,res=>{
      let d=''; res.on('data',c=>d+=c);
      res.on('end',()=>{
        try{resolve(JSON.parse(d));}catch(e){reject(e);}
      });
    });
    req.on('error',reject); req.write(b); req.end();
  });
}

async function loadCandles(coin,interval,limit=260){
  const ms={'1m':60000,'5m':300000,'15m':900000,'30m':1800000,'1h':3600000,'4h':14400000};
  const span=(ms[interval]||3600000)*limit;
  const raw=await hlGet({type:'candleSnapshot',req:{coin,interval,startTime:Date.now()-span,endTime:Date.now()}});
  if(!Array.isArray(raw)) throw new Error('Bad candle response');
  return raw.map(k=>({open:+k.o,high:+k.h,low:+k.l,close:+k.c,time:k.t}));
}

/* WS management */
let wsA=null,wsB=null,reconnTimer=null,hbTimer=null,lastMsg=Date.now(),wsWant=false;

function connectHL(){
  if(!wsWant) return;
  clearTimeout(reconnTimer); clearInterval(hbTimer);
  try{wsA&&wsA.terminate();}catch{}
  try{wsB&&wsB.terminate();}catch{}
  state.connected=false;

  const coin=state.pair, interval=state.tf;
  addLog('Connecting HL WS ('+coin+' '+interval+')...','info');

  // Load candles via REST
  loadCandles(coin,interval,260)
    .then(data=>{
      state.candles=data;
      if(!state.price) state.price=data[data.length-1].close;
      addLog('HL REST: '+data.length+' candles loaded, last='+data[data.length-1].close.toFixed(4),'info');
    })
    .catch(e=>addLog('HL REST error: '+e.message,'warn'));

  // WS A — live price via allMids
  wsA=new WebSocket(HL_WS);
  wsA.on('open',()=>{
    state.connected=true; lastMsg=Date.now();
    wsA.send(JSON.stringify({method:'subscribe',subscription:{type:'allMids'}}));
    addLog('HL WS connected','info');
    // Heartbeat: ping every 20s to keep Railway proxy alive
    hbTimer=setInterval(()=>{
      if(!wsWant){clearInterval(hbTimer);return;}
      if(Date.now()-lastMsg>30000){addLog('HL WS silent 30s - reconnect','warn');connectHL();return;}
      try{if(wsA.readyState===WebSocket.OPEN)wsA.ping();}catch{}
    },20000);
  });
  wsA.on('message',raw=>{
    try{
      const msg=JSON.parse(raw);
      if(msg.channel!=='allMids') return;
      const mids=msg.data&&msg.data.mids;
      if(!mids) return;
      const price=parseFloat(mids[state.pair]||mids[state.pair+'-PERP']);
      if(!price||isNaN(price)) return;
      lastMsg=Date.now(); state.price=price;
      const arr=state.candles;
      if(arr.length){
        const last=arr[arr.length-1];
        arr[arr.length-1]={...last,close:price,
          high:Math.max(last.high,price),low:Math.min(last.low,price)};
      }
    }catch(e){addLog('WS msg error: '+e.message,'warn');}
  });
  const onDisconnect=(code,reason)=>{
    state.connected=false;
    addLog('HL WS disconnected ('+code+') '+String(reason).slice(0,50),'warn');
    if(wsWant) reconnTimer=setTimeout(connectHL,3000);
  };
  wsA.on('close',onDisconnect);
  wsA.on('error',err=>{
    state.connected=false;
    addLog('HL WS error: '+(err&&err.message?err.message:String(err)),'warn');
    if(wsWant) reconnTimer=setTimeout(connectHL,3000);
  });

  // WS B — candle updates
  wsB=new WebSocket(HL_WS);
  wsB.on('open',()=>{
    wsB.send(JSON.stringify({method:'subscribe',subscription:{type:'candle',coin,interval}}));
  });
  wsB.on('message',raw=>{
    try{
      const msg=JSON.parse(raw);
      if(msg.channel!=='candle'||!msg.data) return;
      const k=msg.data;
      const c={open:+k.o,high:+k.h,low:+k.l,close:+k.c,time:k.t};
      const arr=state.candles; if(!arr.length) return;
      if(c.time===arr[arr.length-1].time) arr[arr.length-1]=c;
      else{arr.push(c);if(arr.length>350)arr.shift();}
    }catch{}
  });
  wsB.on('error',()=>{});
}

function startHL(){wsWant=true;connectHL();}
function stopHL(){
  wsWant=false; state.connected=false;
  clearTimeout(reconnTimer); clearInterval(hbTimer);
  try{wsA&&wsA.terminate();}catch{}
  try{wsB&&wsB.terminate();}catch{}
}

/* ═══════════════════════════════════════════════════════
   TRADE MANAGEMENT
═══════════════════════════════════════════════════════ */
function openTrade(dir,price){
  const{leverage:lev,capitalPct:cp,riskPct:rp,tpPct:tpp,equity:eq}=state;
  const margin=eq*(cp/100);
  if(margin<5){addLog('Insufficient capital','warn');return;}
  const arr=state.candles;
  const cl=arr.map(c=>c.close),hi=arr.map(c=>c.high),lo=arr.map(c=>c.low);
  const atrVal=iATR(hi,lo,cl)?.atr||0;
  const slD=atrVal>0?Math.max(atrVal*2.0,price*(rp/lev/100)):price*(rp/lev/100);
  const tpD=(tpp/100/lev)*price;
  const sl=dir==='LONG'?price-slD:price+slD;
  const tp=dir==='LONG'?price+tpD:price-tpD;
  state.equity=eq-margin;
  state.trailMile=0;
  state.position={
    dir,pair:state.pair,entryPrice:price,
    qty:(margin*lev)/price,margin,leverage:lev,
    notional:margin*lev,sl,tp,origSL:sl,
    liqPrice:dir==='LONG'?price*(1-0.9/lev):price*(1+0.9/lev),
    pnl:0,pnlPct:0,currentPrice:price,
    time:new Date().toLocaleTimeString('bg-BG'),reason:'',
  };
  addLog('['+dir+'] '+state.pair+' @ '+price.toFixed(4)+
    ' SL:'+sl.toFixed(4)+' TP:'+tp.toFixed(4)+' '+lev+'x','success');
}

function closeTrade(price,reason){
  const pos=state.position; if(!pos) return;
  const raw=pos.dir==='LONG'?(price-pos.entryPrice)*pos.qty:(pos.entryPrice-price)*pos.qty;
  const pnl=raw*pos.leverage,pct=(raw/pos.entryPrice)*100*pos.leverage;
  const win=pnl>=0;
  state.equity+=pos.margin+pnl;
  state.lastClosedBar=state.candles.length; // cooldown reference
  state.position=null; state.trailMile=0;
  state.stats.wins+=win?1:0; state.stats.losses+=win?0:1;
  state.stats.pnl+=pnl; state.stats.trades+=1;
  state.trades.unshift({
    id:Date.now(),pair:pos.pair,dir:pos.dir,
    entry:pos.entryPrice,exit:price,
    qty:pos.qty,margin:pos.margin,lev:pos.leverage,
    pnl,pnlPct:pct,
    time:new Date().toLocaleTimeString('bg-BG'),reason,
  });
  if(state.trades.length>100) state.trades.pop();
  addLog((win?'[WIN]':'[LOSS]')+' '+pos.dir+' '+pos.pair+
    ' @ '+price.toFixed(4)+' PnL:'+(pnl>=0?'+':'')+
    pnl.toFixed(2)+'$ ('+pct.toFixed(2)+'%) '+reason,win?'success':'warn');
}

/* ═══════════════════════════════════════════════════════
   BOT LOOP (every 3s — не е агресивен)
═══════════════════════════════════════════════════════ */
let botTimer=null;
function tick(){
  const arr=state.candles;
  if(!arr||arr.length<65) return;
  const cl=arr.map(c=>c.close),hi=arr.map(c=>c.high),lo=arr.map(c=>c.low);
  const price=state.price||cl[cl.length-1];
  const pos=state.position;

  // Update floating PnL
  if(pos){
    const raw=pos.dir==='LONG'?(price-pos.entryPrice)*pos.qty:(pos.entryPrice-price)*pos.qty;
    pos.pnl=raw*pos.leverage;
    pos.pnlPct=(raw/pos.entryPrice)*100*pos.leverage;
    pos.currentPrice=price;
  }

  // TP / SL check
  if(pos){
    const hitTP=pos.dir==='LONG'?price>=pos.tp:price<=pos.tp;
    const hitSL=pos.dir==='LONG'?price<=pos.sl:price>=pos.sl;
    if(hitTP){closeTrade(price,'Take Profit');return;}
    if(hitSL){
      const raw=pos.dir==='LONG'?price-pos.entryPrice:pos.entryPrice-price;
      closeTrade(price,raw>=0?'Trailing SL (profit locked)':'Stop Loss');
      return;
    }
    // Progressive trailing SL
    const raw=pos.dir==='LONG'?price-pos.entryPrice:pos.entryPrice-price;
    const pnlPct=(raw/pos.entryPrice)*100*pos.leverage;
    const mile=Math.floor(pnlPct/10);
    if(mile>=1&&mile>state.trailMile){
      state.trailMile=mile;
      const lockPct=mile===1?2:10*(mile-1);
      const move=(lockPct/100/pos.leverage)*pos.entryPrice;
      const newSL=pos.dir==='LONG'?pos.entryPrice+move:pos.entryPrice-move;
      if(pos.dir==='LONG'?newSL>pos.sl:newSL<pos.sl){
        pos.sl=newSL;
        addLog('Trail SL +'+lockPct+'% locked @ '+newSL.toFixed(4)+'  (pos +'+pnlPct.toFixed(1)+'%)','info');
      }
    }
  }

  // Signal
  const sig=computeSignal(hi,lo,cl,pos);
  state.signal=sig;
  if(pos&&sig.action==='CLOSE'){closeTrade(price,sig.reason);return;}
  if(!pos&&(sig.action==='OPEN_LONG'||sig.action==='OPEN_SHORT')){
    openTrade(sig.action==='OPEN_LONG'?'LONG':'SHORT',price);
    if(state.position) state.position.reason=sig.signal||sig.reason;
  }
}

function startBot(){
  state.running=true; startHL();
  clearInterval(botTimer);
  botTimer=setInterval(tick,3000); // every 3s
  addLog('BOT1 started','success');
  addLog('Strategy: ST-flip required for exit | 5-bar cooldown on re-entry','info');
}
function stopBot(){
  state.running=false; clearInterval(botTimer); stopHL();
  addLog('BOT1 stopped','warn');
}

/* ═══════════════════════════════════════════════════════
   SSE BROADCAST (every 1s)
═══════════════════════════════════════════════════════ */
const clients=new Set();
setInterval(()=>{
  if(!clients.size) return;
  const d='data:'+JSON.stringify({
    running:state.running, pair:state.pair, tf:state.tf,
    leverage:state.leverage, capitalPct:state.capitalPct,
    riskPct:state.riskPct, tpPct:state.tpPct,
    equity:state.equity, position:state.position, trailMile:state.trailMile,
    stats:state.stats, trades:state.trades.slice(0,50),
    log:state.log.slice(0,30), price:state.price,
    connected:state.connected, signal:state.signal,
  })+'\n\n';
  for(const r of clients){try{r.write(d);}catch{clients.delete(r);}}
},1000);

/* ═══════════════════════════════════════════════════════
   SELF-PING (keeps Railway proxy alive)
═══════════════════════════════════════════════════════ */
setInterval(()=>{
  try{
    const r=http.request({hostname:'127.0.0.1',port:PORT,path:'/health',method:'GET'},()=>{});
    r.on('error',()=>{}); r.end();
  }catch{}
},25000);

/* ═══════════════════════════════════════════════════════
   HTTP SERVER
═══════════════════════════════════════════════════════ */
const server=http.createServer((req,res)=>{
  const url=new URL(req.url,'http://localhost');

  if(url.pathname==='/health'||url.pathname==='/ping'){
    res.writeHead(200,{'Content-Type':'text/plain'});
    res.end('OK'); return;
  }

  if(url.pathname==='/events'){
    res.writeHead(200,{
      'Content-Type':'text/event-stream',
      'Cache-Control':'no-cache',
      'Connection':'keep-alive',
      'Access-Control-Allow-Origin':'*',
    });
    res.write('retry:3000\n\n');
    clients.add(res);
    req.on('close',()=>clients.delete(res));
    return;
  }

  if(url.pathname==='/control'&&req.method==='POST'){
    let body=''; req.on('data',d=>body+=d);
    req.on('end',()=>{
      try{
        const cmd=JSON.parse(body);
        if(cmd.action==='start'){
          if(cmd.pair)       state.pair=cmd.pair;
          if(cmd.tf)         state.tf=cmd.tf;
          if(cmd.leverage)   state.leverage=+cmd.leverage;
          if(cmd.capitalPct) state.capitalPct=+cmd.capitalPct;
          if(cmd.riskPct)    state.riskPct=+cmd.riskPct;
          if(cmd.tpPct)      state.tpPct=+cmd.tpPct;
          startBot();
        }
        if(cmd.action==='stop') stopBot();
        if(cmd.action==='settings'){
          if(cmd.pair)       state.pair=cmd.pair;
          if(cmd.tf)         state.tf=cmd.tf;
          if(cmd.leverage)   state.leverage=+cmd.leverage;
          if(cmd.capitalPct) state.capitalPct=+cmd.capitalPct;
          if(cmd.riskPct)    state.riskPct=+cmd.riskPct;
          if(cmd.tpPct)      state.tpPct=+cmd.tpPct;
        }
        res.writeHead(200,{'Content-Type':'application/json'});
        res.end('{"ok":true}');
      }catch{res.writeHead(400);res.end('{"ok":false}');}
    }); return;
  }

  res.writeHead(200,{'Content-Type':'text/html;charset=utf-8'});
  res.end(HTML);
});

server.listen(PORT,'0.0.0.0',()=>{
  console.log('============================');
  console.log('BOT1 on port '+PORT);
  console.log('Node: '+process.version);
  console.log('============================');
  const wasRunning=loadState();
  if(wasRunning){
    addLog('Auto-resuming after restart...','info');
    setTimeout(startBot,2000);
  }
});
