import FlowTemporalStringOptionProvided

/-!
Supply the sample, retrieve the actual method on the branded receiver,
evaluate the optional first argument and allocate the options object.
Read the receiver slot before inspecting the field bag or copying the
operand. Return the real options identity and source value, so the next
plan can use them for every Get.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOptionComposition
open Objects Objects.Temporal Objects.Temporal.CoerceOption TemporalStringOption
open Objects.Temporal.Options (Step Field ascii)
open TemporalInvalid (Realm Live)
open TemporalTypes (TypeErrorInfo Global)
open TemporalRound (Held Created Converted Point)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff allocate allocate_iff)
open TemporalInvalidComposition (test_step)
open Values (Text)
open Rounding (Mode)
variable {p : TemporalStringOption.Program} {a b : Point} {out : TemporalStringOption.Output}
  {arg : Option Point} {m : Mode} {u : Text} {args actual : List V} {x : V}
  {S : Type} {sys : Machine S} {r : Realm} {e : TypeErrorInfo} {i j : ObjectId}
  {w t v z y : World S} {strict : Bool} {s : Sample} {f : Family}

open TemporalInvalidComposition (member member_step gate gate_iff)
open TemporalDeltaComposition (stored stored_iff)
open TemporalWorld (path path_step)

def body (r : Realm) (p : TemporalStringOption.Program) (a : Point) (arg : Option Point)
    (i j : ObjectId) (args actual : List V) : Code S Unit :=
  seq (gate p.site i (args ++ actual ++ [.object j])) <|
    seq (stored i a.payload) <| seq (inspect p.input.family p.test.literal actual) (operand r arg)

theorem body_iff (seen : Provided r w p.input.family p.test.literal actual t)
    (ext : t.extendsHeap v) :
    Flow.Runs sys (body r p a arg i j args actual) v () z ↔
      TemporalInvalid.Enters p.site v i (args ++ actual ++ [.object j]) ∧
      v.internal i = some a.payload ∧ Operand r v arg z := by
  rw [body,TemporalInvalidComposition.gate_step,TemporalDeltaComposition.slot_step]
  refine and_congr_right' (and_congr_right' ?_)
  rw [seq_iff]
  constructor
  · rintro ⟨_,visited,copy⟩
    cases (inspect_iff seen ext).mp visited
    exact operand_iff.mp copy
  · exact fun h => ⟨_,(inspect_iff seen ext).mpr rfl,operand_iff.mpr h⟩

def entry (strict : Bool) (r : Realm) (p : TemporalStringOption.Program) (a : Point)
    (arg : Option Point) (i : ObjectId) (args : List V) (s : Sample) : Code S (ObjectId × V) :=
  (sample r s).bind fun x =>
    seq (path strict {} r.root r.fn p.site.target) <| seq (ensure (r.calls r.fn)) <|
      seq (member r p.site i) <| (arguments r p.test.literal).bind fun actual =>
        (allocate (config r p.bag x)).bind fun j =>
          seq (body r p a arg i j args actual) (.done (j,x))

def Opened (strict : Bool) (r : Realm) (p : TemporalStringOption.Program) (a : Point)
    (arg : Option Point) (i : ObjectId) (args : List V) (s : Sample) (w : World S)
    (j : ObjectId) (x : V) (z : World S) : Prop :=
  ∃ t actual y v, Supplied r w s x t ∧ Bound r t p a arg i args ∧
    TemporalBuiltin.Resolved strict t.heap r.root r.fn p.site.target ∧
    r.calls r.fn = true ∧ TemporalInvalid.MemberLookup r p.site t i ∧
    Provided r t p.input.family p.test.literal actual y ∧ j = y.heap.nodes.length ∧
    v = y.push (config r p.bag x) none ∧
    TemporalInvalid.Enters p.site v i (args ++ actual ++ [.object j]) ∧
    v.internal i = some a.payload ∧ Operand r v arg z

theorem entry_iff (clean : Clear r w) (ctx : Bound r w p a arg i args) :
    Flow.Runs sys (entry strict r p a arg i args s) w (j,x) z ↔
      Opened strict r p a arg i args s w j x z := by
  rw [entry,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,supply,tail⟩
    have init := sample_iff.mp supply
    have wt := (sample_frame init).1
    rw [path_step,test_step,member_step,Flow.Runs.bind_iff] at tail
    obtain ⟨resolved,callable,read,_,_,given,tail⟩ := tail
    have before := ctx.later wt
    have sent := (arguments_iff (clean.preserved wt) before.admitted).mp given
    obtain ⟨_,_,made,tail⟩ := Flow.Runs.bind_iff.mp tail
    obtain ⟨rfl,rfl⟩ := allocate_iff.mp made
    obtain ⟨_,run,done⟩ := seq_iff.mp tail
    cases done
    exact ⟨_,_,_,_,init,before,resolved,callable,read,sent,rfl,rfl,
      (body_iff sent (World.push_preserves _ _ _)).mp run⟩
  · rintro ⟨_,_,_,_,init,before,resolved,callable,read,sent,rfl,rfl,run⟩
    have clean' := clean.preserved (sample_frame init).1
    refine ⟨_,_,sample_iff.mpr init,?_⟩
    rw [path_step,test_step,member_step,Flow.Runs.bind_iff]
    exact ⟨resolved,callable,read,_,_,(arguments_iff clean' before.admitted).mpr sent,
      Flow.Runs.bind_iff.mpr ⟨_,_,allocate_iff.mpr ⟨rfl,rfl⟩,seq_iff.mpr
        ⟨_,(body_iff sent (World.push_preserves _ _ _)).mpr run,.done⟩⟩⟩

end JsProof.Test262.TemporalStringOptionComposition
