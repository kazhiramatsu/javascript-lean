import DescentSource

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

namespace JsProof.Descent.SourceTests

private def rejected (s : String) : Bool :=
  match Source.parseOne s with
  | .error _ => true
  | .ok _ => false

-- Valid strict module syntax outside the descending fragment.
example : rejected "" = true := by rfl
example : rejected " " = true := by rfl
example : rejected "export {};" = true := by rfl
example : rejected "function f(n){return n;}" = true := by rfl
example : rejected "function f(n){return \nn===0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function f(n){return \rn===0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function f(n){return \r\nn===0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function f(n){return \u2028n===0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function f(n){return \u2029n===0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function f(n){return /*\n*/n===0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function f(n){return // text\nn===0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function f(n){return /* text */n===0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function f(n){returnn===0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function f(n){return (n)===0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function f(n){return x===0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function f(n){return n===0n?0n:x+f(n-1n);}" = true := by rfl
example : rejected "function f(n){return n===0n?0n:n+f(x-1n);}" = true := by rfl
example : rejected "function f(n){return n===0n?0n:n+g(n-1n);}" = true := by rfl
example : rejected "function f(n){return n==0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function f(n){return n===0?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function f(n){return n===0x0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function f(n){return n===1_0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function f(n){return n===0n?-1n:n+f(n-1n);}" = true := by rfl
example : rejected "function f(n){return n===0n?0n:n+f(n-0n);}" = true := by rfl
example : rejected "function f(n){return n===0n?0n:n+f(n+1n);}" = true := by rfl
example : rejected "function f(n){return n===0n?0n:n+f(n-1);}" = true := by rfl
example : rejected "function f(n){return n===0n?0n:n/f(n-1n);}" = true := by rfl
example : rejected "function f(n){return n===0n?0n:n**f(n-1n);}" = true := by rfl
example : rejected "function f(n){return n===0n?0n:n+f(n,n-1n);}" = true := by rfl
example : rejected "function f(n){return n===0n?0n:f(n-1n)+n;}" = true := by rfl
example : rejected "function f(n){return n===0n?0n:n+f(n)-1n;}" = true := by rfl
example : rejected "function f(n){return n===0n?0n:n+f(n-1n)}" = true := by rfl
example : rejected "function f(n){return n===0n?0n:n+f(n-1n);return n;}" = true := by rfl
example : rejected "function f(n){return n===0n?0n:n+f(n-1n);};" = true := by rfl
example : rejected "function f(n){return n===0n?0n:n+f(n-1n);}1;" = true := by rfl
example : rejected "export default function f(n){return n===0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "async function f(n){return n===0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function* f(n){return n===0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function f(n=0n){return n===0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function f(n,x){return n===0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function n(n){return n ===0n?0n:n+ff(n-1n);}" = true := by rfl
example : rejected "function n(n){return n===0n?0n:n+n(n-1n);}" = true := by rfl
example : rejected "function $π(n){return n===0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function \\u0066(n){return n===0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function f(n){return n===0n?0n:n+f(n-1n);}\nfunction g(x){return x;}" = true := by rfl
example : rejected "function f(n){return n===0n?0n:n+(n-1n);}" = true := by rfl

-- Invalid strict module syntax.
example : rejected "function let(n){return n===0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function await(n){return n===0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function eval(n){return n===0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function f(arguments){return n===0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function f(n,n){return n===0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function 2f(n){return n===0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function f(n){return n===0n?0n:n+f(n-01n);}" = true := by rfl
example : rejected "function f(n){return n===0n?0n:n+f(n-1nf);}" = true := by rfl
example : rejected "function f(n){return n===0n?0n:n+f(n--1n);}" = true := by rfl
example : rejected "function f(n){return n= = =0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function f(n){return n====0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function f(n){return n===0n?:n+f(n-1n);}" = true := by rfl
example : rejected "function f(n){return n===0n?0n:n+*f(n-1n);}" = true := by rfl
example : rejected "function f(n){return n===0n?0n:n+f(n-1n);" = true := by rfl
example : rejected "function f(n){return n===0n?0n:n+f(n-1n);}}" = true := by rfl
example : rejected "function f(n){return n===0n?0n:n+f(n-1n);}function f(n){return n===0n?0n:n+f(n-1n);}" = true := by rfl
example : rejected "function f(n){return n===0n?0n:n+f(n-1n);}@" = true := by rfl
example : rejected "function f(n){return n===0n?0n:n+f(n-);}" = true := by rfl
example : rejected "function f(n){return n===0n?0n:n+f(n 1n);}" = true := by rfl
example : rejected "function f(n){return n===0n?0n:n f(n-1n);}" = true := by rfl
example : rejected "function f(n){return n===0n?0n:n+1f(n-1n);}" = true := by rfl
example : rejected "function f(n){return n===0n?0n:n++f(n-1n);}" = true := by rfl
example : rejected "export export function f(n){return n===0n?0n:n+f(n-1n);}" = true := by rfl

end JsProof.Descent.SourceTests
