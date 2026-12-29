import Test262ThisAccessorNumbers

/-!
The projected Script interpreter uses Get or Set on the installed object. The arbitrary fallback is irrelevant in every successful access, including the heap that is passed forward. The numeric client requires a nonempty list of checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThisAccessor
open GeneratorMeta (V key ascii num str flag unpack repack)
open ObjectBox (World Brand realm put initial)
open Objects (ObjectId Object Descriptor Key)
open Objects.ArrayCallback (BindsThis bindThis bindThis_iff)
open Values (Text)

def unused : Calls := fun _ _ _ h => (.normal .undef,h)

def observe (strict : Bool) (s : Start) (op : Op) : Option (V × World) := do
  let call := handler unused strict s.fn op
  let self := Objects.Value.object s.owner
  match op with
  | .read => do
    let (.normal v,t) ← Objects.get call s.heap s.owner (key "foo") self 1 | none
    pure (v,t)
  | .write _ incoming => do
    let (.normal .true,t) ← Objects.set call s.heap s.owner (key "foo")
      (num incoming) self 1 | none
    pure (← ObjectBox.lookup t "x",t)

theorem observed (ok : effect strict s op t) :
    observe strict s op = some (.object s.owner,t) := by
  have step := ok unused
  cases op with
  | read =>
    have read := Objects.get_iff.mp step
    dsimp only [observe]
    rw [read]
    rfl
  | write old incoming =>
    obtain ⟨wrote,read⟩ := step
    dsimp only [observe]
    rw [Objects.set_iff.mp wrote]
    change (do pure (← ObjectBox.lookup t "x",t)) = _
    rw [read]
    rfl

inductive Client where
  | own (source : Source) (op : Op) (guarded : Bool)
  | numeric (first : Query) (rest : List Query)
  deriving Lean.ToExpr

structure Program where
  scriptDirective : Bool
  functionDirective : Bool
  client : Client
  deriving Lean.ToExpr

def Program.mode (strict : Bool) (p : Program) :=
  strict || p.scriptDirective || p.functionDirective

def sameObject (guarded : Bool) (x y : V) :=
  if guarded then ObjectBox.strict x y else Properties.same x y

def run (strict : Bool) (p : Program) : Option World := do
  match p.client with
  | .own source op guarded => do
    guard (source ≠ Source.prototype)
    let s ← setup source op
    let (v,t) ← observe (p.mode strict) s op
    guard (sameObject guarded v (.object s.owner))
    pure t
  | .numeric first rest => do
    let s ← setup .prototype .read
    sequence s.fn (p.mode strict) s.heap (first::rest)

def Runs (strict : Bool) (p : Program) (t : World) : Prop :=
  match p.client with
  | .own source op _ =>
    source ≠ Source.prototype ∧ ∃ s, setup source op = some s ∧ effect (p.mode strict) s op t
  | .numeric first rest =>
    ∃ s, setup .prototype .read = some s ∧ Operations s.fn (p.mode strict) s.heap (first::rest) t

theorem same (guarded : Bool) (i : ObjectId) :
    sameObject guarded (.object i) (.object i) = true := by
  cases guarded
  · exact (Properties.same_iff (.object i) (.object i)).mpr rfl
  · exact decide_eq_true (show Objects.Value.object i = .object i from rfl)

theorem run_iff : run strict p = some t ↔ Runs strict p t := by
  rw [run,Runs]
  cases p.client with
  | own source op guarded =>
    constructor
    · intro ok
      obtain ⟨_,test,ok⟩ := unpack ok
      obtain ⟨s,ready,ok⟩ := unpack ok
      obtain ⟨⟨v,last⟩,called,ok⟩ := unpack ok
      obtain ⟨_,_,done⟩ := unpack ok
      cases done
      have frame := original ready (allowed test) (p.mode strict)
      cases Option.some.inj (called.symm.trans (observed frame))
      exact ⟨allowed test,s,ready,frame⟩
    · rintro ⟨own,s,ready,frame⟩
      have start : (guard (source ≠ Source.prototype) : Option Unit) = some () := by
        rw [guard,ite_eq_left own];rfl
      have equal : (guard (sameObject guarded (.object s.owner) (.object s.owner)) :
          Option Unit) = some () := by rw [same];rfl
      exact repack start (repack ready (repack (observed frame) (repack equal rfl)))
  | numeric first rest =>
    constructor
    · intro ok
      obtain ⟨s,setup,steps⟩ := unpack ok
      exact ⟨s,setup,sequence_iff.mp steps⟩
    · rintro ⟨s,ready,steps⟩
      exact repack ready (sequence_iff.mpr steps)

end JsProof.Test262.ThisAccessor
