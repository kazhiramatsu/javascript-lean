import Test262ModuleCoordinationSyntax

/-!
The callback in the middle of the chain must return the promise from
third.then. A missing return, a line terminator after return, a changed
catch slot or an additional argument changes this protocol.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleCoordination.Read
open Values
open Modules (File)
open JsProof.Test262.Runtime (Lexeme Tokens)
open ModuleAsync (Reader)
open ModuleAsync.Read (take sameLine)
open ModuleLive.Parse (binding)
open ModuleSync.Read (field)
open ModuleDeferredGraph.Read (localName)
open ModuleSourceBinding.Read (parse Parsed parsed)

def caught (n : String) : Reader (String × Text) := fun ts => do
  let ⟨.word k,_⟩ :: t ← take [.word "try",.lc,.word n,.dot] ts | none
  guard ((ModuleDeferred.mapped (.name k)).isSome)
  let (slot,t) ← field (← take [.semi,.rc,.word "catch",.lp,.word "error",.rp,.lc] t)
  return ((k,slot),← take [.eq,.word "error",.semi,.rc] t)

def thenBody (ts : Tokens) : Option Tokens := do
  let t ← take [.dot,.word "then",.lp,.lp,.rp] ts
  take [.lc] (← arrow t)

def terminal (n k : String) : Reader Text := fun ts => do
  let t ← take [.word "return"] (← thenBody ts)
  guard (sameLine t)
  let t ← thenBody (← take [.word "third"] t)
  let (x,t) ← binding (← take [.word "let"] t)
  guard (localName x && x != n)
  let (slot,t) ← field (← take [.eq,.word n,.dot,.word k,.semi] t)
  let t ← take [.eq,.word x,.semi,.rc,.rp] t
  let t := (take [.semi] t).getD t
  return (slot,← take [.rc,.rp,.dot,.word "then",.lp,.word "resolveDone",.comma,
    .word "rejectDone",.rp,.semi] t)

def watches (ts : Tokens) : Option Watches := do
  let (keys,shared,t) ← match fromShared reactions ts with
    | some (x,t) => some (reactions,x,t)
    | none => (fromShared alternate ts).map fun pair => (alternate,pair)
  let ((target,n),t) ← deferred t
  let ((k,a),t) ← caught n t
  let ((k',b),t) ← caught n (← thenBody (← take [.word "first"] t))
  guard (k == k')
  let (c,[]) ← terminal n k (← take [.word "resolveSecond",.lp,.rp,.semi,.rc,.rp] t) | none
  guard (a != b && a != c && b != c)
  return ⟨shared,keys,target,n,k,a,b,c⟩

def decode : List File → Option Program
  | [r,p,w,s] => do
    let e ← parse root r
    let a ← parse producer p
    let b ← parse watches w
    let _ ← parse shared s
    return ⟨r.name,e,p.name,a,w.name,b,s.name,none⟩
  | [r,p,d,w,s] => do
    let e ← parse root r
    let a ← parse producer p
    let f ← parse bridge d
    let b ← parse watches w
    let _ ← parse shared s
    return ⟨r.name,e,p.name,a,w.name,b,s.name,some (d.name,f)⟩
  | _ => none

inductive Reads : List File → Program → Prop where
  | direct : Parsed root r e → Parsed producer p a → Parsed watches w b → Parsed shared s () →
      Reads [r,p,w,s] ⟨r.name,e,p.name,a,w.name,b,s.name,none⟩
  | via : Parsed root r e → Parsed producer p a → Parsed bridge d f → Parsed watches w b →
      Parsed shared s () →
      Reads [r,p,d,w,s] ⟨r.name,e,p.name,a,w.name,b,s.name,some (d.name,f)⟩

theorem decoded {files p} (h : decode files = some p) : Reads files p := by
  unfold decode at h
  split at h
  · obtain ⟨_,e,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨_,a,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨_,b,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨⟨⟩,s,h⟩ := Objects.Assign.bind_some_iff.mp h
    cases h
    exact .direct (parsed e) (parsed a) (parsed b) (parsed s)
  · obtain ⟨_,e,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨_,a,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨_,f,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨_,b,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨⟨⟩,s,h⟩ := Objects.Assign.bind_some_iff.mp h
    cases h
    exact .via (parsed e) (parsed a) (parsed f) (parsed b) (parsed s)
  · contradiction

end JsProof.Test262.ModuleCoordination.Read
