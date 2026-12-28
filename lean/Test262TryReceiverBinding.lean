import Test262TryReceiverThis

/-!
Object IDs 9 and 10 identify distinct ordinary function instances. Install writes a member on a new object and reads its value. Assignment to the catch identifier updates its own frame. The call re-reads e after that assignment. The unobserved completion slot of the handler is discarded at the enclosing IIFE boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryReceiver
open TryCatch (World State V Action Handler calls property key fetch write read assign localBlock accept)
open GeneratorMeta (unpack repack)
open JsProof.Values (Text)

inductive Source where
  | localName (initial before during after : Text)
  | direct
  | method
  | replace (other : Write)
  deriving Lean.ToExpr

structure Program where
  src : Source
  first : Write
  result : Text
  deriving Lean.ToExpr

def text (s : Text) := Objects.Value.primitive (.text s)
def flag (v : Bool) := Objects.Value.primitive (.flag v)

def Program.initial (p : Program) : World :=
  match p.src with
  | .localName v _ _ _ =>
    TryCatch.realm [TryCatch.global "res1" (flag false),TryCatch.global "res2" (flag false),
      TryCatch.global "res3" (flag false)] [(p.first.name,text v),("foo",.object 9)] {}
  | _ => TryCatch.realm [TryCatch.global "global" (.object 1),TryCatch.global "result" .undef]
      [("obj",.object 2)] {prototype := some 0}

def Program.target (p : Program) : V → Option Write
  | .object 9 => some p.first
  | .object 10 => match p.src with | .replace other => some other | _ => none
  | _ => none

def install (s : World) (v : V) : Option (V × World) := do
  let .object i ← fetch false "obj" s | none
  let t ← put s i "test" v
  let f ← property t (.object i) "test"
  pure (f,t)

def Program.attempt (p : Program) : Action := fun s => do
  match p.src with
  | .localName .. =>
    let f ← fetch false "foo" s
    pure (.thrown f,s)
  | .method =>
    let (v,t) ← install s (.object 9)
    pure (.thrown v,t)
  | _ => pure (.thrown (.object 9),s)

def Program.rebind (p : Program) (s : World) : Option World := do
  match p.src with
  | .replace _ =>
    let (v,t) ← install s (.object 10)
    write false "e" v t
  | _ => pure s

def Program.invoke (p : Program) (s : World) : Option World := do
  let f ← fetch false "e" s
  let w ← p.target f
  w.dispatch false .undef s

theorem invoked_iff {p : Program} {s t} :
    p.invoke s = some t ↔
    ∃ f w, fetch false "e" s = some f ∧ p.target f = some w ∧ w.Executed false .undef s t := by
  constructor
  · intro hit
    obtain ⟨_,found,hit⟩ := unpack hit
    obtain ⟨_,body,hit⟩ := unpack hit
    exact ⟨_,_,found,body,dispatch_iff.mp hit⟩
  · rintro ⟨_,_,found,body,hit⟩
    exact repack found (repack body (dispatch_iff.mpr hit))

def probe (x flagName : String) (expected : Text) (s : World) : Option World := do
  let .primitive value ← fetch false x s | none
  write false flagName (flag (Harness.strict value (.text expected))) s

def Program.before (p : Program) (s : World) : Option World :=
  match p.src with
  | .localName _ v _ _ => probe p.first.name "res1" v s
  | _ => p.rebind s

def Program.after (p : Program) (s : World) : Option World := do
  match p.src with
  | .localName _ _ v _ => probe p.first.name "res2" v s
  | _ =>
    let global ← fetch false "global" s
    let value ← property s global p.first.name
    write false "result" value s

def Program.finish (p : Program) (s : World) : Option World :=
  match p.src with
  | .localName _ _ _ v => probe p.first.name "res3" v s
  | _ => some s

def Program.handler (p : Program) : Handler := fun v => localBlock [("e",v)] (fun s => do
  let a ← p.before s
  let t ← p.invoke a
  let w ← p.after t
  pure (.normal none,w))

def Program.run (p : Program) : Option World := do
  let t ← accept p.attempt p.handler p.initial
  p.finish t

end JsProof.Test262.TryReceiver
