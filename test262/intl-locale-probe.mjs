// Independent probes for capability classification only. Self-contained
// so capabilities.mjs can serialize this function into its child process.
export function localeProbeCapabilities() {
  function attempt(fn) {
    try {return fn();} catch (e) {return {error:e.name,message:e.message};}
  }
  function value(x) {return x===undefined?"<undefined>":x;}
  const locale=tag=>new Intl.Locale(tag);
  const directions={};
  for(const language of ["und","en","ar","tlh","qfz","abcdefgh","pa","pa-PK","ur"]) {
    const scripts=language==="pa"||language==="pa-PK"?[""]:
      language==="ur"?["Aran"]:["","Latn","Arab","Zyyy","Zinh","Zzzz","Brai","Aaaa","Qaaq","True","Zxxx"];
    directions[language]={};
    for(const script of scripts) {
      const tag=script?language+"-"+script:language;
      directions[language][script||"base"]=attempt(()=>{
        const l=locale(tag),info=l.getTextInfo(),dir=value(info.direction);
        if(script) return dir;
        const m=l.maximize();
        return {dir,own:Object.hasOwn(info,"direction"),max:String(m),
          script:value(m.script),maxDir:value(m.getTextInfo().direction)};
      });
    }
  }
  const order=[],all=[];
  const vars=attempt(()=>{
    const fields={calendar:"gregory",caseFirst:"upper",collation:"zhuyin",hourCycle:"h24",
      language:"de",numberingSystem:"latn",numeric:false,region:"DE",script:"Latn",variants:"fonipa-1996"};
    const options=new Proxy({},{
      get(_,k) {
        all.push(String(k));
        if(!Object.hasOwn(fields,k)) return undefined;
        order.push("get "+k);
        return k==="numeric"?false:{toString(){order.push("toString "+k);return fields[k];}};
      }
    });
    const l=new Intl.Locale({toString(){order.push("tag toString");return "en";}},options);
    return {tag:String(l),variants:value(l.variants),supported:"variants" in Intl.Locale.prototype,
      fromTag:value(locale("de-fonipa-1996").variants)};
  });
  const collections={};
  for(const tag of ["abcdefgh","abcdefgh-u-co-phonebk","abcdefgh-u-nu-arab","und","und-BD","und-SA",
    "tlh","qfz","en","ar","ar-SA","hi","und-Latn-US","und-US-u-nu-latn"]) {
    collections[tag]=attempt(()=>{
      const l=locale(tag);
      return {language:l.language,collations:l.getCollations(),numbering:l.getNumberingSystems(),
        match:Intl.NumberFormat.supportedLocalesOf(tag),
        lookup:Intl.NumberFormat.supportedLocalesOf(tag,{localeMatcher:"lookup"})};
    });
  }
  const french={};
  for(const notation of ["standard","compact"]) {
    french[notation]=attempt(()=>{
      const reads=[];
      const pr=new Intl.PluralRules("fr",new Proxy({notation},{get(o,k,r){
        reads.push(String(k));return Reflect.get(o,k,r);
      }}));
      const sample={};
      for(const n of [1e6,1.5e6,1e-6,2e6,2.5e6,3e-6,1.999,1.5,2.1,999999,1000001])
        sample[String(n)]=pr.select(n);
      return {options:pr.resolvedOptions(),sample,reads};
    });
  }
  const reductions={};
  for(const tag of ["und","und-Thai","und-419","und-150","und-AT","aae-Latn-IT",
    "aae-Thai-CO","und-CW","und-US","zh-Hant","zh-Hani","pap","und-AN","und-001"]) {
    reductions[tag]=attempt(()=>{
      const input=locale(tag),larger=input.maximize();
      return {max:String(larger),min:String(input.minimize()),composed:String(larger.minimize())};
    });
  }
  const collations = {};
  for (const tag of ["de-u-co-phonebk","en-u-co-phonebk","de","en","zh-u-co-pinyin"]) {
    collations[tag] = [undefined,"pinyin","phonebk","invalid","eor"].map(collation =>
      attempt(() => new Intl.Collator(tag,{collation}).resolvedOptions()));
  }
  const keywords = {};
  for (const [field,code,values] of [
    ["numeric","kn",[true,false]], ["caseFirst","kf",["upper","lower","false"]]
  ]) {
    for (const value of [undefined,...values]) {
      const tag = value === undefined ? "en" : "en-u-"+code+"-"+value;
      keywords[field+" "+tag] = values.map(v => attempt(() => {
        const resolved = new Intl.Collator(tag,{[field]:v}).resolvedOptions();
        return [resolved.locale,resolved[field]];
      }));
    }
  }
  return {directions,vars,order,all,collections,french,reductions,collations,keywords};
}
