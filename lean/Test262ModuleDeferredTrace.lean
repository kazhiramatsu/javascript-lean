import Test262ModuleDeferredEdges

/-!
Read a complete root, including the original Test262 observations. A
captured namespace is a local const, available to later accesses only.
No source prefix, fixture path or unconsumed statement selects a result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.ModuleDeferredGraph.Read
open Values
open JsProof.Test262.Runtime (Lexeme Tokens)
open ModuleAsync (Reader)
open ModuleAsync.Read (take)
open ModuleDeferred.Read (log lengthExpr)
open ModuleLive.Parse (literal)
open ModuleSourceRealm.Read (ending same)
open ModuleSourceBinding.Read (parse Parsed parsed)
open Modules (File)

def array : Nat → Reader (List Datum)
  | 0,_ => none
  | _+1,⟨.rb,_⟩ :: ts => some ([],ts)
  | fuel+1,ts => do
    let (x,t) ← literal ts
    match t with
    | ⟨.rb,_⟩ :: u => return ([x],u)
    | ⟨.comma,_⟩ :: u =>
      let (xs,u) ← array fuel u
      return (x::xs,u)
    | _ => none

def access : Reader (String × String)
  | ⟨.word x,_⟩ :: ⟨.dot,_⟩ :: ⟨.word k,_⟩ :: ts => do
    guard (localName x)
    return ((x,k),ts)
  | _ => none

def step : Reader Step := fun ts => do
  if let some t := take ([.word "assert",.dot,.word "compareArray",.lp] ++ log ++ [.comma,.lb]) ts then
    let (xs,t) ← array (t.length+1) t
    return (.compare xs,← ending t)
  if let some t := take same ts then
    if let some (⟨.number n,_⟩ :: u) := take (lengthExpr ++ [.comma]) t then
      return (.length n,← ending u)
    if let ⟨.word name,_⟩ :: ⟨.lb,_⟩ :: rest := t then
      guard (localName name)
      let ⟨.str label,_⟩ :: u ← take [.word "Symbol",.dot,.word "toStringTag",.rb,.comma] rest | none
      return (.tag name label,← ending u)
    let ((x,k),u) ← access t
    let (v,u) ← literal (← take [.comma] u)
    return (.value x k v,← ending u)
  if let some t := take (log ++ [.eq,.lb,.rb,.semi]) ts then return (.clear,t)
  if let ⟨.word "const",_⟩ :: ⟨.word x,_⟩ :: ⟨.eq,_⟩ :: t := ts then
    guard (localName x)
    let ((y,k),u) ← access t
    return (.capture x y k,← take [.semi] u)
  let ((x,k),u) ← access ts
  return (.enter x k,← take [.semi] u)

def tail : Nat → Tokens → Option (List Step × Bool)
  | 0,_ => none
  | _+1,[] => some ([],false)
  | fuel+1,t => do
    if let some [] := take [.word "$DONE",.lp,.rp,.semi] t then return ([],true)
    let (a,t) ← step t
    let (as',done) ← tail fuel t
    return (a::as',done)

def main (ts : Tokens) : Option Main := do
  let (es,t) ← edges (ts.length+1) ts
  let (ss,done) ← tail (t.length+1) t
  return ⟨es,ss,done⟩

def others : List File → Option (List (String × Dependency))
  | [] => some []
  | f::fs => do return (f.name,← parse dependency f) :: (← others fs)

def decode : List File → Option Program
  | [] => none
  | f::fs => do return ⟨f.name,← parse main f,← others fs⟩

inductive Dependencies : List File → List (String × Dependency) → Prop where
  | nil : Dependencies [] []
  | cons : Parsed dependency f d → Dependencies fs ds → Dependencies (f::fs) ((f.name,d)::ds)

inductive Reads : List File → Program → Prop where
  | complete : Parsed main f r → Dependencies fs ds → Reads (f::fs) ⟨f.name,r,ds⟩

theorem read_all {fs ds} (ok : others fs = some ds) : Dependencies fs ds := by
  induction fs generalizing ds with
  | nil => cases ok; exact .nil
  | cons f fs ih =>
    unfold others at ok
    obtain ⟨_,step,ok⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨_,more,ok⟩ := Objects.Assign.bind_some_iff.mp ok
    cases ok
    exact .cons (parsed step) (ih more)

theorem decoded {files p} (ok : decode files = some p) : Reads files p := by
  cases files with
  | nil => cases ok
  | cons f fs =>
    unfold decode at ok
    obtain ⟨_,first,ok⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨_,more,ok⟩ := Objects.Assign.bind_some_iff.mp ok
    cases ok
    exact .complete (parsed first) (read_all more)

end JsProof.Test262.ModuleDeferredGraph.Read
