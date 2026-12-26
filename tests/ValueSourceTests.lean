import ValueSource

-- The AST expectations and syntactic refusals below reduce in the kernel.
namespace JsProof.Values.SourceTests

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def body (expr : String) : Option (Tree Atom) :=
  match Source.parseAll ("function f(x){return " ++ expr ++ ";}") with
  | .ok [d] => some d.body
  | _ => none

private def rejected (src : String) : Bool :=
  match Source.parseAll src with
  | .error _ => true
  | .ok _ => false

-- Declaration order, visibility, parameter names and byte offsets.
theorem inventory : Source.parseAll "function f(x){return \"😀\";}\r\nexport function g(z){return z?.[7];}" =
    .ok [⟨"f", 0, false, "x", .leaf (.lit (.text [55357, 56832]))⟩,
         ⟨"g", 31, true, "z", .leaf (.unit true 7)⟩] := by rfl

-- Supported trees. Negation binds before equality. Parentheses restore
-- a new logical context, and conditional branches associate to the right.
example : body "x" = some (.leaf .input) := by rfl
example : body "true" = some (.leaf (.lit (.flag true))) := by rfl
example : body "false" = some (.leaf (.lit (.flag false))) := by rfl
example : body "null" = some (.leaf (.lit .null)) := by rfl
example : body "undefined" = some (.leaf (.lit .undef)) := by rfl
example : body "0" = some (.leaf (.lit (.number false 0))) := by rfl
example : body "+0" = some (.leaf (.lit (.number false 0))) := by rfl
example : body "-0" = some (.leaf (.lit (.number true 0))) := by rfl
example : body "9007199254740993" = some (.leaf (.lit (.number false 9007199254740993))) := by rfl
example : body "- 85" = some (.leaf (.lit (.number true 85))) := by rfl
example : body "0n" = some (.leaf (.lit (.big 0))) := by rfl
example : body "-0n" = some (.leaf (.lit (.big 0))) := by rfl
example : body "-17n" = some (.leaf (.lit (.big (-17)))) := by rfl
example : body "9007199254740993n" = some (.leaf (.lit (.big 9007199254740993))) := by rfl
example : body "NaN" = some (.leaf (.lit .nan)) := by rfl
example : body "Infinity" = some (.leaf (.lit (.infinity false))) := by rfl
example : body "-Infinity" = some (.leaf (.lit (.infinity true))) := by rfl
example : body "\"\"" = some (.leaf (.lit (.text []))) := by rfl
example : body "'a\\t\\x41'" = some (.leaf (.lit (.text [97, 9, 65]))) := by rfl
example : body "\"😀\"" = some (.leaf (.lit (.text [55357, 56832]))) := by rfl
example : body "\"\\uD800\"" = some (.leaf (.lit (.text [55296]))) := by rfl
example : body "\"\\u{1F600}\"" = some (.leaf (.lit (.text [55357, 56832]))) := by rfl
example : body "\"a\\\r\nb\"" = some (.leaf (.lit (.text [97, 98]))) := by rfl
example : body "\"/*\" || \"x\"" = some (.bin .orOp (.leaf (.lit (.text [47, 42]))) (.leaf (.lit (.text [120])))) := by rfl
example : body "x.length" = some (.leaf (.length false)) := by rfl
example : body "x?.length" = some (.leaf (.length true)) := by rfl
example : body "x [0]" = some (.leaf (.unit false 0)) := by rfl
example : body "x?.[7]" = some (.leaf (.unit true 7)) := by rfl
example : body "x.length > 7" = some (.leaf (.longer 7)) := by rfl
example : body "!(x.length > 0)" = some (.neg (.leaf (.longer 0))) := by rfl
example : body "x === null" = some (.leaf (.test .isNull)) := by rfl
example : body "x === undefined" = some (.leaf (.test .isUndefined)) := by rfl
example : body "x == null" = some (.leaf (.test .isNullish)) := by rfl
example : body "x !== null" = some (.neg (.leaf (.test .isNull))) := by rfl
example : body "x !== undefined" = some (.neg (.leaf (.test .isUndefined))) := by rfl
example : body "x != null" = some (.neg (.leaf (.test .isNullish))) := by rfl
example : body "x === 0" = some (.leaf (.test .isZero)) := by rfl
example : body "x === -0" = some (.leaf (.test .isZero)) := by rfl
example : body "x !== +0" = some (.neg (.leaf (.test .isZero))) := by rfl
example : body "Object.is(x, -0)" = some (.leaf (.test .isNegZero)) := by rfl
example : body "Object.is(x, +0)" = some (.leaf (.test .isPosZero)) := by rfl
example : body "Object.is(x, 0)" = some (.leaf (.test .isPosZero)) := by rfl
example : body "Number.isNaN(x)" = some (.leaf (.test .isNaN)) := by rfl
example : body "Number.isFinite(x)" = some (.leaf (.test .isFinite)) := by rfl
example : body "!Number.isFinite(x)" = some (.neg (.leaf (.test .isFinite))) := by rfl
example : body "!(x === null)" = some (.neg (.leaf (.test .isNull))) := by rfl
example : body "!!x" = some (.neg (.neg (.leaf .input))) := by rfl
example : body "x ? true : false" = some (.cond (.leaf .input) (.leaf (.lit (.flag true))) (.leaf (.lit (.flag false)))) := by rfl
example : body "x ? true : false ? x : true" = some (.cond (.leaf .input) (.leaf (.lit (.flag true))) (.cond (.leaf (.lit (.flag false))) (.leaf .input) (.leaf (.lit (.flag true))))) := by rfl
example : body "x ? true ? x : false : true" = some (.cond (.leaf .input) (.cond (.leaf (.lit (.flag true))) (.leaf .input) (.leaf (.lit (.flag false)))) (.leaf (.lit (.flag true)))) := by rfl
example : body "x ?? true ? false : x" = some (.cond (.bin .coalesce (.leaf .input) (.leaf (.lit (.flag true)))) (.leaf (.lit (.flag false))) (.leaf .input)) := by rfl
example : body "x && !true ? x ?? false : !x || true" = some (.cond (.bin .andOp (.leaf .input) (.neg (.leaf (.lit (.flag true))))) (.bin .coalesce (.leaf .input) (.leaf (.lit (.flag false)))) (.bin .orOp (.neg (.leaf .input)) (.leaf (.lit (.flag true))))) := by rfl
example : body "x?.[0] ?? \"\"" = some (.bin .coalesce (.leaf (.unit true 0)) (.leaf (.lit (.text [])))) := by rfl
example : body "x !== null && x !== undefined && x.length > 3 ? x[3] : undefined" = some (.cond (.bin .andOp (.bin .andOp (.neg (.leaf (.test .isNull))) (.neg (.leaf (.test .isUndefined)))) (.leaf (.longer 3))) (.leaf (.unit false 3)) (.leaf (.lit .undef))) := by rfl
example : body "x && true && false" = some (.bin .andOp (.bin .andOp (.leaf .input) (.leaf (.lit (.flag true)))) (.leaf (.lit (.flag false)))) := by rfl
example : body "(x && true) && false" = some (.bin .andOp (.bin .andOp (.leaf .input) (.leaf (.lit (.flag true)))) (.leaf (.lit (.flag false)))) := by rfl
example : body "x && (true && false)" = some (.bin .andOp (.leaf .input) (.bin .andOp (.leaf (.lit (.flag true))) (.leaf (.lit (.flag false))))) := by rfl
example : body "x && true || false" = some (.bin .orOp (.bin .andOp (.leaf .input) (.leaf (.lit (.flag true)))) (.leaf (.lit (.flag false)))) := by rfl
example : body "(x && true) || false" = some (.bin .orOp (.bin .andOp (.leaf .input) (.leaf (.lit (.flag true)))) (.leaf (.lit (.flag false)))) := by rfl
example : body "x && (true || false)" = some (.bin .andOp (.leaf .input) (.bin .orOp (.leaf (.lit (.flag true))) (.leaf (.lit (.flag false))))) := by rfl
example : body "(x && true) ?? false" = some (.bin .coalesce (.bin .andOp (.leaf .input) (.leaf (.lit (.flag true)))) (.leaf (.lit (.flag false)))) := by rfl
example : body "x && (true ?? false)" = some (.bin .andOp (.leaf .input) (.bin .coalesce (.leaf (.lit (.flag true))) (.leaf (.lit (.flag false))))) := by rfl
example : body "x || true && false" = some (.bin .orOp (.leaf .input) (.bin .andOp (.leaf (.lit (.flag true))) (.leaf (.lit (.flag false))))) := by rfl
example : body "(x || true) && false" = some (.bin .andOp (.bin .orOp (.leaf .input) (.leaf (.lit (.flag true)))) (.leaf (.lit (.flag false)))) := by rfl
example : body "x || (true && false)" = some (.bin .orOp (.leaf .input) (.bin .andOp (.leaf (.lit (.flag true))) (.leaf (.lit (.flag false))))) := by rfl
example : body "x || true || false" = some (.bin .orOp (.bin .orOp (.leaf .input) (.leaf (.lit (.flag true)))) (.leaf (.lit (.flag false)))) := by rfl
example : body "(x || true) || false" = some (.bin .orOp (.bin .orOp (.leaf .input) (.leaf (.lit (.flag true)))) (.leaf (.lit (.flag false)))) := by rfl
example : body "x || (true || false)" = some (.bin .orOp (.leaf .input) (.bin .orOp (.leaf (.lit (.flag true))) (.leaf (.lit (.flag false))))) := by rfl
example : body "(x || true) ?? false" = some (.bin .coalesce (.bin .orOp (.leaf .input) (.leaf (.lit (.flag true)))) (.leaf (.lit (.flag false)))) := by rfl
example : body "x || (true ?? false)" = some (.bin .orOp (.leaf .input) (.bin .coalesce (.leaf (.lit (.flag true))) (.leaf (.lit (.flag false))))) := by rfl
example : body "(x ?? true) && false" = some (.bin .andOp (.bin .coalesce (.leaf .input) (.leaf (.lit (.flag true)))) (.leaf (.lit (.flag false)))) := by rfl
example : body "x ?? (true && false)" = some (.bin .coalesce (.leaf .input) (.bin .andOp (.leaf (.lit (.flag true))) (.leaf (.lit (.flag false))))) := by rfl
example : body "(x ?? true) || false" = some (.bin .orOp (.bin .coalesce (.leaf .input) (.leaf (.lit (.flag true)))) (.leaf (.lit (.flag false)))) := by rfl
example : body "x ?? (true || false)" = some (.bin .coalesce (.leaf .input) (.bin .orOp (.leaf (.lit (.flag true))) (.leaf (.lit (.flag false))))) := by rfl
example : body "x ?? true ?? false" = some (.bin .coalesce (.bin .coalesce (.leaf .input) (.leaf (.lit (.flag true)))) (.leaf (.lit (.flag false)))) := by rfl
example : body "(x ?? true) ?? false" = some (.bin .coalesce (.bin .coalesce (.leaf .input) (.leaf (.lit (.flag true)))) (.leaf (.lit (.flag false)))) := by rfl
example : body "x ?? (true ?? false)" = some (.bin .coalesce (.leaf .input) (.bin .coalesce (.leaf (.lit (.flag true))) (.leaf (.lit (.flag false))))) := by rfl

-- Valid JavaScript beyond this grammar. These are unsupported inputs.
example : rejected "function f(x){return x[8];}" = true := by rfl
example : rejected "function f(x){return x?.[8];}" = true := by rfl
example : rejected "function f(x){return x[-1];}" = true := by rfl
example : rejected "function f(x){return x[0n];}" = true := by rfl
example : rejected "function f(x){return x[\"0\"];}" = true := by rfl
example : rejected "function f(x){return x.length > 8;}" = true := by rfl
example : rejected "function f(x){return x.length > -1;}" = true := by rfl
example : rejected "function f(x){return x?.length > 1;}" = true := by rfl
example : rejected "function f(x){return x?.x;}" = true := by rfl
example : rejected "function f(x){return x[0].length;}" = true := by rfl
example : rejected "function f(x){return x?.[0]?.length;}" = true := by rfl
example : rejected "function f(x){return x?.(1);}" = true := by rfl
example : rejected "function f(x){return !x === null;}" = true := by rfl
example : rejected "function f(x){return !x.length > 0;}" = true := by rfl
example : rejected "function f(x){return !!x === 0;}" = true := by rfl
example : rejected "function f(x){return x == 0;}" = true := by rfl
example : rejected "function f(x){return x == undefined;}" = true := by rfl
example : rejected "function f(x){return x === 0n;}" = true := by rfl
example : rejected "function f(x){return x === 1;}" = true := by rfl
example : rejected "function f(x){return x === false;}" = true := by rfl
example : rejected "function f(x){return null === x;}" = true := by rfl
example : rejected "function f(x){return x === null === true;}" = true := by rfl
example : rejected "function f(x){return Object.is(x, NaN);}" = true := by rfl
example : rejected "function f(x){return Object.is(y, 0);}" = true := by rfl
example : rejected "function f(x){return Object.is(x, 1);}" = true := by rfl
example : rejected "function f(x){return Object.is(x, -0, 4);}" = true := by rfl
example : rejected "function f(x){return Number.isNaN(y);}" = true := by rfl
example : rejected "function f(x){return Number.isFinite(x, 0);}" = true := by rfl
example : rejected "function f(x){return Number.isInteger(x);}" = true := by rfl
example : rejected "function f(x){return Number.isFinite.call(null, x);}" = true := by rfl
example : rejected "function f(x){return isNaN(x);}" = true := by rfl
example : rejected "function f(x){return String(x);}" = true := by rfl
example : rejected "function f(x){return x + 1;}" = true := by rfl
example : rejected "function f(x){return x && f(x);}" = true := by rfl
example : rejected "function f(x){return foo;}" = true := by rfl
example : rejected "function f(x){return new Object();}" = true := by rfl
example : rejected "function f(x){return x || {};}" = true := by rfl
example : rejected "function f(x){return +1n;}" = true := by rfl
example : rejected "function f(x){return 0x10;}" = true := by rfl
example : rejected "function f(x){return 1e3;}" = true := by rfl
example : rejected "function f(x){return 1_000;}" = true := by rfl
example : rejected "function f(x){return 0.1;}" = true := by rfl
example : rejected "function f(x){return x?.5:0;}" = true := by rfl
example : rejected "function f(x){return x /* blank */ ?? 0;}" = true := by rfl
example : rejected "function f(x){return \nx;}" = true := by rfl
example : rejected "function f(x){return \r\n(x);}" = true := by rfl
example : rejected "function f(x){return \rx;}" = true := by rfl
example : rejected "function f(x){return \u2028x;}" = true := by rfl
example : rejected "function f(x){return \u2029x;}" = true := by rfl
example : rejected "function f(x){return /*\n*/x;}" = true := by rfl
example : rejected "function f(x){return // comment\r\nx;}" = true := by rfl
example : rejected "function f(x){return x; return x;}" = true := by rfl
example : rejected "function f(x){return (x, x);}" = true := by rfl
example : rejected "function f(x){return x++;}" = true := by rfl
example : rejected "function f(x){return --x;}" = true := by rfl
example : rejected "function f(x){return x &&= 0;}" = true := by rfl
example : rejected "function f(x){return x ??= 1;}" = true := by rfl
example : rejected "" = true := by rfl
example : rejected " " = true := by rfl
example : rejected "/* file */" = true := by rfl
example : rejected "export {};" = true := by rfl
example : rejected "function f(x){return x}" = true := by rfl
example : rejected "function f(x){return;}" = true := by rfl
example : rejected "function f(x){return x;} export {};" = true := by rfl
example : rejected "function f(x,y){return x;}" = true := by rfl
example : rejected "function f(){return 3;}" = true := by rfl
example : rejected "function f(x=1){return x;}" = true := by rfl
example : rejected "function f(f){return f;}" = true := by rfl
example : rejected "function f(x){return x;};" = true := by rfl
example : rejected "export default function f(x){return x;}" = true := by rfl
example : rejected "async function f(x){return x;}" = true := by rfl
example : rejected "function* f(x){return x;}" = true := by rfl
example : rejected "function f(ä){return ä;}" = true := by rfl
example : rejected "function f(\\u0078){return x;}" = true := by rfl
example : rejected "function f(x){returnx;}" = true := by rfl
example : rejected "function f(x){return1n;}" = true := by rfl
example : rejected "function Object(x){return x;}" = true := by rfl
example : rejected "function f(Object){return Object;}" = true := by rfl
example : rejected "export function safe(x){return x;} function Object(y){return y;}" = true := by rfl
example : rejected "function Number(x){return x;}" = true := by rfl
example : rejected "function f(Number){return Number;}" = true := by rfl
example : rejected "export function safe(x){return x;} function Number(y){return y;}" = true := by rfl
example : rejected "function NaN(x){return x;}" = true := by rfl
example : rejected "function f(NaN){return NaN;}" = true := by rfl
example : rejected "export function safe(x){return x;} function NaN(y){return y;}" = true := by rfl
example : rejected "function Infinity(x){return x;}" = true := by rfl
example : rejected "function f(Infinity){return Infinity;}" = true := by rfl
example : rejected "export function safe(x){return x;} function Infinity(y){return y;}" = true := by rfl
example : rejected "function undefined(x){return x;}" = true := by rfl
example : rejected "function f(undefined){return undefined;}" = true := by rfl
example : rejected "export function safe(x){return x;} function undefined(y){return y;}" = true := by rfl

-- Invalid module syntax, including forbidden unparenthesized mixtures.
example : rejected "function f(x){return x && true ?? false;}" = true := by rfl
example : rejected "function f(x){return x || true ?? false;}" = true := by rfl
example : rejected "function f(x){return x ?? true && false;}" = true := by rfl
example : rejected "function f(x){return x ?? true || false;}" = true := by rfl
example : rejected "function f(x){return x &&;}" = true := by rfl
example : rejected "function f(x){return x ??;}" = true := by rfl
example : rejected "function f(x){return !;}" = true := by rfl
example : rejected "function f(x){return x || || true;}" = true := by rfl
example : rejected "function f(x){return x ?;}" = true := by rfl
example : rejected "function f(x){return x ? y;}" = true := by rfl
example : rejected "function f(x){return x ? : true;}" = true := by rfl
example : rejected "function f(x){return (x ?? true || false);}" = true := by rfl
example : rejected "function f(x){return x && (true || false ?? x);}" = true := by rfl
example : rejected "function f(x){return x?.[0;}" = true := by rfl
example : rejected "function f(x){return x?.[01];}" = true := by rfl
example : rejected "function f(x){return x[00];}" = true := by rfl
example : rejected "function f(x){return ++0;}" = true := by rfl
example : rejected "function f(x){return --0;}" = true := by rfl
example : rejected "function f(x){return 01n;}" = true := by rfl
example : rejected "function f(x){return 012;}" = true := by rfl
example : rejected "function f(x){return 0nabc;}" = true := by rfl
example : rejected "function f(x){return true false;}" = true := by rfl
example : rejected "function f(x){return true 1n;}" = true := by rfl
example : rejected "function f(x){return 0n0;}" = true := by rfl
example : rejected "function f(x){return x= =0;}" = true := by rfl
example : rejected "function f(x){return x&&&true;}" = true := by rfl
example : rejected "function f(x){return x| |true;}" = true := by rfl
example : rejected "function f(x){return x!==;}" = true := by rfl
example : rejected "function f(x){return x!== =null;}" = true := by rfl
example : rejected "function f(x){return \"unterminated;}" = true := by rfl
example : rejected "function f(x){return \"x\ny\";}" = true := by rfl
example : rejected "function f(x){return \"\\u{110000}\";}" = true := by rfl
example : rejected "function f(x){return \"\\8\";}" = true := by rfl
example : rejected "function f(x){return \"\\01\";}" = true := by rfl
example : rejected "function f(x){return '\\xQ1';}" = true := by rfl
example : rejected "function f(x){return x;} function f(y){return y;}" = true := by rfl
example : rejected "export function f(x){return x;} function f(y){return y;}" = true := by rfl
example : rejected "function f(arguments){return arguments;}" = true := by rfl
example : rejected "function f(eval){return eval;}" = true := by rfl
example : rejected "function let(x){return x;}" = true := by rfl
example : rejected "function f(await){return await;}" = true := by rfl
example : rejected "function f(x){return x;" = true := by rfl
example : rejected "function f(x){return x;} }" = true := by rfl
example : rejected "function f(x){return x;} export function g(x){return x; " = true := by rfl
example : rejected "function f(x){return x;} @" = true := by rfl
example : rejected "function f(x,x){return x;}" = true := by rfl
example : rejected "functionf(x){return x;}" = true := by rfl

end JsProof.Values.SourceTests

#print axioms JsProof.Values.Source.parseAll
#print axioms JsProof.Values.SourceTests.inventory
