// Self-contained for serialization into capabilities.mjs. No source or harness is evaluated.
export function durationSplitCapabilities() {
  const names = ["days","hours","minutes","seconds","milliseconds","microseconds","nanoseconds"];
  const scale = [86400000000000n,3600000000000n,60000000000n,1000000000n,1000000n,1000n,1n];
  const limit = (1n<<53n)*1000000000n;
  const decrement = [0n,0n,0n,0n,1024n,1048576n];
  const formatter = new Intl.DurationFormat();
  const outcomes = [];
  for (let i = 0; i < 6; ++i) {
    for (let j = i+1; j < 7; ++j) {
      const parts = Array(7).fill(0n);
      parts[i] = (limit-1n)/scale[i];
      if (decrement[i]) parts[i] = limit/scale[i]-decrement[i];
      let rest = limit-1n-parts[i]*scale[i];
      for (let k = j; k < 7; ++k) {
        parts[k] = rest/scale[k];
        rest %= scale[k];
      }
      if (rest) throw new Error("duration remainder");
      const steps = [];
      for (const bump of [false,true]) {
        for (const sign of [1n,-1n]) {
          const fields = {};
          let total = 0n;
          for (let k = 0; k < 7; ++k) {
            const n = sign*(parts[k]+BigInt(bump && k===6));
            const x = Number(n);
            if (BigInt(x)!==n) throw new Error("duration component not exact");
            fields[names[k]]=x;
            total+=n*scale[k];
          }
          if (total!==sign*(limit-1n+BigInt(bump))) throw new Error("duration recomposition");
          try { steps.push({type:typeof formatter.format(fields)}); }
          catch (e) { steps.push({error:e.name,message:e.message,range:Object.getPrototypeOf(e)===RangeError.prototype}); }
        }
      }
      outcomes.push({unit:names[i],smaller:names[j],parts:parts.map(String),steps});
    }
  }
  return outcomes;
}
