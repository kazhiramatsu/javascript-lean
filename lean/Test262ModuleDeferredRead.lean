import Test262ModuleDeferredKeyRead
import Test262ModuleSourceBindingRead

/-!
Three complete Modules. The first import executes the setup script. The
second must use a deferred namespace request. The two fixture names are
checked against the supplied graph, not against a table of test paths.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleDeferred
open JsProof.Test262.Runtime (Lexeme Tokens)
open ModuleAsync (Reader)
open ModuleAsync.Read (take)
open Modules (File)

structure Program where
  root : String
  input : Script
  dependency : Dependency
  deriving Repr

namespace Read

def marker (ts : Tokens) : Option Tokens := do
  let ⟨.word "x",false⟩ :: t ← take [.word "class",.word "Marker",.word "extends",
    .word "function",.lp,.word "x",.rp,.lc,.word "return"] ts | none
  let ⟨.str _,_⟩ :: t ← take [.rc,.lc,.word "#mark",.eq] t | none
  let ⟨.word "#mark",false⟩ :: t ← take [.semi,.word "static",.word "mark",.lp,.word "obj",.rp,
    .lc,.word "new",.word "Marker",.lp,.word "obj",.rp,.semi,.rc,.word "static",.word "access",
    .lp,.word "obj",.rp,.lc,.word "return"] t | none
  let t ← take [.word "in",.word "obj",.semi,.rc,.rc,.word "assert",.dot,.word "throws",.lp,
    .word "TypeError",.comma,.word "function",.lp,.rp,.lc,.word "Marker",.dot,.word "mark",
    .lp,.word "ns",.rp,.semi,.rc,.rp,.semi] t
  take [.word "assert",.dot,.word "sameValue",.lp,.word "false",.comma,.word "Marker",
    .dot,.word "access",.lp,.word "ns",.rp,.rp,.semi] t

def operation : Reader Operation := fun ts => do
  if let some t := take [.word "var",.word "key",.eq] ts then
    let (k,t) ← key t
    keyed k (← take [.semi] t)
  else if let some t := take attempt ts then
    let ⟨.word x,_⟩ :: ⟨.eq,_⟩ :: ⟨.str v,_⟩ :: rest ← take [.word "ns",.dot] t | none
    guard (x == "exported" || x == "notExported")
    return (.assign (.name x) v,← take (.semi :: caught) rest)
  else if let some t := take [.word "Reflect",.dot,.word "setPrototypeOf",.lp,.word "ns",
      .comma,.word "null",.rp,.semi] ts then
    return (.reflect .changeProto,← take [.word "Reflect",.dot,.word "setPrototypeOf",.lp,
      .word "ns",.comma,.lc,.rc,.rp,.semi] t)
  else if let some t := marker ts then return (.reflect .privateField,t)
  else
    let ⟨.word owner,_⟩ :: ⟨.dot,_⟩ :: ⟨.word name,_⟩ :: t := ts | none
    let t ← take [.lp,.word "ns",.rp,.semi] t
    match owner,name with
    | "Reflect","ownKeys" => return (.ownKeys .all,t)
    | "Object","getOwnPropertyNames" => return (.ownKeys .names,t)
    | "Object","getOwnPropertySymbols" => return (.ownKeys .symbols,t)
    | "Object","getPrototypeOf" => return (.reflect .prototype,t)
    | "Object","isExtensible" => return (.reflect .extensible,t)
    | "Object","preventExtensions" => return (.reflect .prevent,t)
    | _,_ => none

def log := [Lexeme.word "globalThis",.dot,.word "evaluations"]
def lengthExpr := log ++ [.dot,.word "length"]

def assertion (ts : Tokens) : Option (Assertion × Tokens) := do
  let t ← take [.word "assert"] ts
  if let some u := take ([.dot,.word "sameValue",.lp] ++ lengthExpr ++ [.comma]) t then
    let ⟨.number n,_⟩ :: rest := u | none
    return (.equal n,← ModuleSourceRealm.Read.ending rest)
  let ⟨.number n,_⟩ :: rest ← take ([.lp] ++ lengthExpr ++ [.word ">"]) t | none
  return (.greater n,← ModuleSourceRealm.Read.ending rest)

def importer (ts : Tokens) : Option Script := do
  let ([.request ⟨a,.javascript,false⟩ .effect],t) ←
    Modules.Parse.imports (← take [.word "import"] ts) | none
  let ([.request ⟨b,.javascript,true⟩ (.namespaceObject "ns")],t) ←
    Modules.Parse.imports (← take [.word "import"] t) | none
  let (first,t) ← assertion t
  let (op,t) ← operation t
  let (last,[]) ← assertion t | none
  return ⟨a,b,first,op,last⟩

def setup (ts : Tokens) : Option Unit := do
  let [] ← take (log ++ [.eq,.lb,.rb,.semi]) ts | none
  return ()

def leaf (ts : Tokens) : Option Dependency := do
  let ⟨.str label,_⟩ :: t ← take (log ++ [.dot,.word "push",.lp]) ts | none
  let t ← take [.rp,.semi,.word "export"] t
  if let some u := take [.word "let",.word "exported",.eq] t then
    let [⟨.number n,_⟩,⟨.semi,_⟩] := u | none
    return ⟨label,.exported n⟩
  let [] ← take [.word "function",.word "then",.lp,.word "cb",.rp,.lc,
    .word "cb",.lp,.rp,.semi,.rc] t | none
  return ⟨label,.thenFunction⟩

def parse (s : String) : Option Script :=
  let cs := bytes s
  (Lex.scan (cs.length+1) true cs).bind importer

open ModuleSourceBinding.Read (Parsed parsed)

def decode : List File → Option Program
  | [root,dep,pre] => do
    let input ← parse root.source
    guard (decide (input.setup = pre.name ∧ input.dependency = dep.name))
    let d ← ModuleSourceBinding.Read.parse leaf dep
    let _ ← ModuleSourceBinding.Read.parse setup pre
    return ⟨root.name,input,d⟩
  | _ => none

inductive Reads : List File → Program → Prop where
  | complete {root dep pre ts input d} :
    Lex.Scanned true (bytes root.source) ts → importer ts = some input →
    input.setup = pre.name → input.dependency = dep.name →
    Parsed leaf dep d → Parsed setup pre () →
    Reads [root,dep,pre] ⟨root.name,input,d⟩

private theorem asserted {b : Bool} {u : Unit} (h : (guard b : Option Unit) = some u) : b = true := by
  cases b <;> first | rfl | cases h

theorem decoded {files p} (h : decode files = some p) : Reads files p := by
  unfold decode at h
  split at h
  · obtain ⟨input,found,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨ts,scan,tokens⟩ := Objects.Assign.bind_some_iff.mp found
    obtain ⟨_,guardOK,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨d,dep,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨⟨⟩,pre,h⟩ := Objects.Assign.bind_some_iff.mp h
    cases h
    have guardOK := of_decide_eq_true (asserted guardOK)
    exact .complete (Lex.scanned scan) tokens guardOK.1 guardOK.2 (parsed dep) (parsed pre)
  · contradiction

end Read
end JsProof.Test262.ModuleDeferred
