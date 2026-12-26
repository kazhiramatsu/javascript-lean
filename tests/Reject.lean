import Frontend
import Machine

/- Fast negative controls, also used to ensure failures preserve the code
   and byte offset. No case expectations are available to the checker. -/
open JsProof

private def code : Result α → String
  | .ok _ => "ok"
  | .error d => d.code

private def parse (s : String) := code (Source.parseAll s)
private def body (e : String) := "function f(x){return " ++ e ++ ";}"
private def header := "{\"schema\":\"js-lean.contract/1\",\"module\":\"m.mjs\",\"mode\":\"strict-module\",\"functions\":["
private def fn := "{\"name\":\"f\",\"args\":{\"x\":\"bigint\"},\"pre\":true,\"post\":{\"return\":\"$x\"}}"
private def spec (entry := fn) := header ++ entry ++ "]}"
private def check (s : String) (entry := fn) := code (frontend "m.mjs" s (spec entry))

#guard parse "" == "empty-module"
#guard parse " \t\r\n " == "empty-module"
#guard parse (body "x" ++ " junk") == "unsupported-syntax"
#guard parse (body "x" ++ "é") == "unsupported-token"
#guard parse "function f(x){return\nx;}" == "unsupported-syntax"
#guard parse "function f(x){return\r\nx;}" == "unsupported-syntax"
#guard parse "function f(x){return x}" == "unsupported-syntax"
#guard parse (body "x" ++ "// trailing") == "unsupported-token"
#guard parse (body "/* skip */ x") == "unsupported-token"
#guard parse (body "x--1n") == "unsupported-token"
#guard parse (body "x - -1n") == "ok"
#guard parse (body "x++1n") == "unsupported-token"
#guard parse (body "x**2n") == "unsupported-token"
#guard parse (body "01n") == "unsupported-literal"
#guard parse (body "1nx") == "unsupported-literal"
#guard parse (body "42") == "unsupported-literal"
#guard parse (body "0x11n") == "unsupported-literal"
#guard parse (body "1_000n") == "unsupported-literal"
#guard parse "function f(x,x){return x;}" == "duplicate-binding"
#guard parse "function eval(x){return x;}" == "invalid-binding"
#guard parse "function f(arguments){return 1n;}" == "invalid-binding"
#guard parse "function f(await){return 1n;}" == "invalid-binding"
#guard parse "function f(x){return \\u0078;}" == "unsupported-token"
#guard parse (body "x" ++ body "x") == "duplicate-declaration"
#guard parse "import {foo} from 'lib';" == "unsupported-token"
#guard parse (body "obj.x") == "unsupported-token"
#guard parse (body "false ? Date.now() : 0n") == "unsupported-token"
#guard parse (body "x = 1n") == "unsupported-syntax"
#guard parse (body "x == 0n") == "unsupported-syntax"
#guard parse (body "x === 0n ? 1n : 2n") == "ok"
#guard parse (body "x && (0n || x)") == "ok"
#guard parse (body "x &&") == "unsupported-syntax"

#guard check (body "x") == "ok"
#guard check (body "x && unknown(x)") == "external-call"
#guard check (body "0n && unknown(x)") == "external-call"
#guard check (body "false ? outside : x") == "unbound-name"
#guard check (body "x(x)") == "indirect-call"
#guard check (body "f(x)") == "recursive-call"
#guard check (body "f()") == "call-domain"
#guard check (body "f(false)") == "call-domain"
#guard check (body "-false") == "unsupported-type"
#guard check (body "1n + true") == "unsupported-type"
#guard check "function f(x){const x=2n;return x;}" == "duplicate-binding"
#guard check "function f(x){const a=b;const b=x;return a;}" == "unbound-name"
#guard check "function f(x){const a=a;return a;}" == "unbound-name"
#guard check "function f(x){const f=x;return f;}" == "duplicate-binding"
#guard check "function f(x){const a=x;return a;}" == "ok"
#guard check (body "x") "" == "missing-contract"
#guard check (body "x") (fn ++ "," ++ fn) == "duplicate-contract"
#guard check (body "x") (fn ++ "," ++ fn.replace "\"f\"" "\"g\"") == "extra-contract"
#guard check (body "x") (fn.replace "\"x\"" "\"y\"") == "argument-mismatch"
#guard check (body "x") (fn.replace "bigint" "number") == "invalid-contract"
#guard check (body "x") (fn.replace "$x" "$other") == "unbound-argument"
#guard check (body "x") (fn.replace "$x" "01n") == "invalid-contract"
#guard check (body "x") (fn.replace "true" "\"1n\"") == "invalid-contract"
#guard check (body "x") (fn.replace "true" "[\"f\",true,true]") == "invalid-contract"
#guard check (body "x") (fn.replace "true" "[\"if\",true,false,\"0n\"]") == "invalid-contract"
#guard check (body "x") (fn.replace "true" "true,\"x\":false") == "invalid-contract"
#guard check (body "x") (fn.replace "true" "true,\"pre\":false") == "duplicate-key"
#guard check (body "x") (fn.replace "true" "true,\"pr\\u0065\":false") == "duplicate-key"
#guard check (body "x") (fn.replace "\"return\":\"$x\"" "") == "invalid-contract"
#guard check (body "x") (fn.replace "\"return\"" "\"throw\":\"RangeError\",\"return\"") == "invalid-contract"
#guard check (body "x") (fn.replace "\"return\":\"$x\"" "\"throw\":\"TypeError\"") == "invalid-contract"
#guard code (Contract.parseAll "wrong.mjs" (spec fn)) == "module-mismatch"
#guard code (Contract.parseAll "m.mjs" ((spec fn) ++ "x")) == "invalid-contract"
#guard code (Contract.parseAll "m.mjs" ((spec fn).replace "/1" "/2")) == "invalid-contract"
#guard code (Contract.parseAll "m.mjs" ((spec fn).replace "strict-module" "script")) == "invalid-contract"
#guard code (Contract.parseJson "{\"a\":true,\"a\":false}") == "duplicate-key"
#guard code (Contract.parseJson "{\"a\":true,}") == "invalid-contract"
#guard code (Contract.parseJson "[false,]") == "invalid-contract"
#guard code (Contract.parseJson "\"a\nb\"") == "invalid-contract"
#guard code (Contract.parseJson "\"\\q\"") == "invalid-contract"

-- A successful parse alone cannot detect incorrect precedence, associativity
-- or evaluation of the wrong operand. Exercise these independently of Node.
private def evaluated (e : String) : Option Completion := do
  let .ok [f] := frontend "m.mjs" (body e) (spec fn) | none
  let .done result _ := run [f] 128 (start f [.big 2]) | none
  return result

#guard evaluated "1n + x * 3n" == some (.ret (.big 7))
#guard evaluated "(1n + x) * 3n" == some (.ret (.big 9))
#guard evaluated "20n / 5n / x" == some (.ret (.big 2))
#guard evaluated "20n / (5n / x)" == some (.ret (.big 10))
#guard evaluated "-5n / x" == some (.ret (.big (-2)))
#guard evaluated "x - -1n" == some (.ret (.big 3))
#guard evaluated "x || 0n && 1n / 0n" == some (.ret (.big 2))
#guard evaluated "0n && 1n / 0n || x" == some (.ret (.big 2))
#guard evaluated "x === 1n + 1n ? 8n : 1n / 0n" == some (.ret (.big 8))
#guard evaluated "false ? 1n : true ? 2n : 3n" == some (.ret (.big 2))
#guard evaluated "true ? false ? 1n : 2n : 3n" == some (.ret (.big 2))
#guard evaluated "x === true" == some (.ret (.boolean false))
#guard evaluated "false || true && false" == some (.ret (.boolean false))
#guard evaluated "1n / (0n && x)" == some .rangeError
