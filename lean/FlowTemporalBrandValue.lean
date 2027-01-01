import FlowTemporalBrandCapture

/-!
Evaluate constructor arguments before allocating the Temporal object.
Record arguments allocate unbranded objects and retain every other
payload in the initial heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBrandComposition
open Objects Objects.Temporal TemporalBrand
open GeneratorMeta (V key num str)
open IntrinsicOwn (Reads HasSlot)
open TemporalWorld
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u : World S}
  {r : TemporalBrand.Realm} {s : Site} {strict : Bool} {global : Object}
  {p : TemporalBrand.Program} {v : V} {i : ObjectId}

open TemporalConstruct (Input)

def construct (r : TemporalBrand.Realm) (input : Input) : Code S V :=
  match input.evaluate with
  | none => .blocked "invalid Temporal constructor arguments"
  | some d =>
    (Flow.Plan.action (fun w => w.create r.prototype d) "invalid Temporal payload").bind
      fun i => .done (.object i)

theorem construct_iff {input : Input} :
    Runs sys (construct r input) w v t ↔ ∃ i, v = .object i ∧ Constructed r w input i t := by
  unfold construct
  cases eval : input.evaluate with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,_,_,good,_⟩
      rw [eval] at good; cases good
  | some d =>
    constructor
    · intro ok
      obtain ⟨i,_,built,done⟩ := Runs.bind_iff.mp ok
      cases done
      have valid := TemporalConstruct.valid eval
      have got := Runs.action_iff.mp built
      obtain ⟨_,_,canonical,made⟩ := World.created w r.prototype valid.2.2.2
      cases Option.some.inj (got.symm.trans canonical)
      exact ⟨i,rfl,d,eval,valid,got,made⟩
    · rintro ⟨_,rfl,_,hit,_,built,_⟩
      cases Option.some.inj (eval.symm.trans hit)
      exact Runs.bind (Runs.action_iff.mpr built) .done

def argument (r : TemporalBrand.Realm) : Argument → Code S V
  | .text x => .done (.primitive (.text x))
  | .record name x y =>
    seq (ensure (Argument.record name x y).valid)
      ((allocate (record r name x y)).bind fun i => .done (.object i))
  | .instanceValue input => construct r input

theorem argument_iff {arg : Argument} :
    Runs sys (argument r arg) w v t ↔ Evaluated r w arg v t := by
  constructor
  · intro ok
    cases arg with
    | text => cases ok; exact .text
    | record =>
      obtain ⟨_,check,rest⟩ := seq_iff.mp ok
      obtain ⟨safe,rfl⟩ := ensure_iff.mp check
      obtain ⟨_,_,got,done⟩ := Runs.bind_iff.mp rest
      obtain ⟨rfl,rfl⟩ := allocate_iff.mp got
      cases done
      exact .recordValue safe
    | instanceValue =>
      obtain ⟨_,rfl,made⟩ := construct_iff.mp ok
      exact .instanceValue made
  · intro ok
    cases ok with
    | text => exact .done
    | recordValue safe =>
      exact seq_iff.mpr ⟨_,ensure_iff.mpr ⟨safe,rfl⟩,
        Runs.bind (allocate_iff.mpr ⟨rfl,rfl⟩) .done⟩
    | instanceValue made => exact construct_iff.mpr ⟨_,rfl,made⟩

theorem valid_argument {arg : Argument} (ok : Evaluated r w arg v t) :
    arg.valid = true ∧ w.extendsHeap t := by
  cases ok with
  | text => exact ⟨rfl,World.unchanged _⟩
  | recordValue safe => exact ⟨safe,World.push_preserves _ _ _⟩
  | instanceValue made =>
    obtain ⟨_,eval,_,_,created⟩ := made
    refine ⟨?_,created.2.2.2.2.2.2⟩
    rw [Argument.valid,eval]; rfl

end JsProof.Test262.TemporalBrandComposition
