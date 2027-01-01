import FlowKeyedBrandProbe

/-!
Resolve the method in the lexical environment of the claim.
Its optional local declaration is visible only to that callback.
The descriptor and control cases share the same saved getter kind.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedBrandComposition
open Values Objects Flow.Linear KeyedBrand
open Keyed (Method Slots slot)
open GeneratorMeta (V num)
open KeyedGate (Trace invoke)
variable {s t : Env} {k : Brand} {item : Item} {c : Claim} {x : Command}
  {xs ys : List Command} {p : KeyedBrand.Program} {strict : Bool}


def locate (e : Env) (src : Source) : Code Env Brand :=
  fetch (origin e src) fun pair =>
    insist (pair.2.supported pair.1) (.done pair.1)

theorem locate_eq (e : Env) (src : Source) (s : Env) :
    effect (locate e src) s = (resolve e src).map fun b => (b,s) := by
  rw [locate,Flow.Linear.lookup,resolve]
  cases origin e src with
  | none => rfl
  | some pair =>
    obtain ⟨b,m⟩ := pair
    dsimp only [Bind.bind,Option.bind]
    rw [Flow.Linear.test]
    cases m.supported b <;> rfl

theorem locate_iff {e : Env} {src : Source} :
    Trace (locate e src) s k t ↔ Resolved e src k ∧ s = t := by
  rw [Trace,trace_iff,locate_eq,← resolve_iff]
  cases resolve e src with
  | none => exact ⟨(fun bad => nomatch bad),fun bad => nomatch bad.1⟩
  | some _ => constructor <;> intro h <;> first | cases h;exact ⟨rfl,rfl⟩ | obtain ⟨h,rfl⟩ := h;cases h;rfl

def claim (c : Claim) : Code Env Unit :=
  .read fun e =>
    (locate (e.extend c.localVar) c.source).bind fun k =>
    (arguments 1 c.args).bind fun _ => reject k c.receiver

theorem claim_iff :
    Trace (claim c) s () t ↔ Rejected s c ∧ t = s := by
  rw [Trace,trace_iff,claim,effect,Flow.Linear.sequence,locate_eq]
  unfold Rejected
  rw [show (∃ k, Resolved (s.extend c.localVar) c.source k ∧ Blocks k c.receiver) ↔
      (∃ k, resolve (s.extend c.localVar) c.source = some k ∧ Blocks k c.receiver)
      from exists_congr fun _ => and_congr_left fun _ => resolve_iff.symm]
  cases resolve (s.extend c.localVar) c.source with
  | none =>
    constructor
    · intro bad;cases bad
    · rintro ⟨⟨_,bad,_⟩,_⟩;cases bad
  | some k =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [Flow.Linear.sequence,arguments_eq]
    change effect (reject k c.receiver) s = some ((),t) ↔ _
    constructor
    · intro ok
      obtain ⟨blocks,same⟩ := reject_iff.mp (trace_iff.mpr ok)
      exact ⟨⟨k,rfl,blocks⟩,same.symm⟩
    · rintro ⟨⟨j,eq,blocks⟩,rfl⟩;cases eq
      exact trace_iff.mp (reject_iff.mpr ⟨blocks,rfl⟩)

theorem universal {W A : Type} (ok : Trace (claim c) s () t) :
    t = s ∧ ∃ k, Resolved (s.extend c.localVar) c.source k ∧
      ∀ slots v, Item.Realizes slots v c.receiver → ∀ (start : W)
        (next : ObjectId → Code W (Objects.Completion A)),
        Trace (invoke slots k v next) start .typeError start := by
  obtain ⟨⟨b,got,bad⟩,same⟩ := claim_iff.mp ok
  exact ⟨same,b,got,fun _ _ h => before_body (s := s) (reject_iff.mpr ⟨bad,rfl⟩) h⟩

def command : Command → Code Env Unit
  | .declare d => .read fun e => .write (e.declare d) (.done ())
  | .descriptor kind => .read fun e =>
      insist (Method.size.supported kind) (.write {e with getter := some kind} (.done ()))
  | .control name => .read fun e =>
      (locate e .getter).bind fun k =>
        fetch (e.lookup name) fun actual => checkSize k actual
  | .rejected task => claim task

theorem command_iff :
    Trace (command x) s () t ↔ Step s t x := by
  cases x with
  | rejected task => exact claim_iff
  | declare d =>
    rw [Trace,store_trace,← run_iff]
    rfl
  | descriptor kind =>
    rw [Trace,store_trace,← run_iff,command,store_read,run,insist]
    cases Method.size.supported kind <;> rfl
  | control name =>
    rw [Trace,store_trace,← run_iff,command,store_read,run,store_bind,locate_eq]
    cases resolve s .getter with
    | none => rfl
    | some kind =>
      dsimp only [Bind.bind,Option.bind,Option.map]
      rw [store_fetch]
      cases s.lookup name with
      | none => rfl
      | some actual =>
        dsimp only [Bind.bind,Option.bind]
        rw [checkSize_eq]
        by_cases eq : actual = kind
        · rw [ite_eq_left eq,decide_eq_true eq];rfl
        · rw [ite_eq_right eq,decide_eq_false eq];rfl

end JsProof.Test262.KeyedBrandComposition
