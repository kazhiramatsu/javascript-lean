import Test262RegExpResultProbeLiteral

/-! Limit the monitored fragment to direct exec on a new RegExp.
The only writes before verification are the initializer and the
definition. Preserve an optional groups binding as a real alias. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpResultProbe
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open TypedArrayBrands (Tokens Reader)
open RegExpMeasured (expr literal)
open Assignments (ascii)

def directCall : Reader RegExpMeasured.Expr
  | .word src::.dot::.word "exec"::.lp::.text s::.rp::t => do
    return (⟨.exec,← literal src,s⟩,t)
  | _ => none

def suffix (d : Bool) : Reader Bool
  | .dot::.word "indices"::.semi::t => do
    guard d
    return (true,t)
  | .semi::t => some (false,t)
  | _ => none

def aliasName (name : String) : Site → Reader (Option String)
  | .array,t => some (none,t)
  | .root,.word "let"::.word alias::.gt::.word ref::.dot::.word "groups"::.semi::t => do
    guard (ref == name && safe alias && alias != name)
    return (some alias,t)
  | _,_ => none

def result (counter : String) (site : Site) : Reader (Destination × RegExpMeasured.Expr)
  | .word "let"::.word name::.gt::t => do
    guard (safe name && counter != name)
    let (e,t) ← directCall t
    let (d,t) ← suffix e.pattern.rule.indices t
    let (alias,rest) ← aliasName name site t
    guard (alias != some counter)
    return ((⟨name,d,alias⟩,e),rest)
  | _ => none

def observeCount (counter : String) : Reader Nat
  | .word "assert"::.dot::.word "sameValue"::.lp::.word id::.comma::.decimal n::.rp::.semi::t => do
    guard (counter == id && n ≤ 9007199254740991)
    return (n,t)
  | _ => none

def watched : Reader Monitor
  | .word "let"::.word counter::.gt::.decimal 0::.semi::t => do
    guard (safe counter)
    let ((site,k),t) ← installation counter t
    let ((dst,e),t) ← result counter site t
    let (n,t) ← observeCount counter t
    let ((field,f),rest) ← assertion (dst.alias.getD dst.name) t
    guard (field == k)
    return (⟨counter,site,k,dst,e,n,field,f⟩,rest)
  | _ => none

end JsProof.Test262.RegExpResultProbe
