import FlowClassOrdinaryTag
import FlowClassInspect
import FlowClassLinearFallback
import FlowClassLineage
import ObjectTagBound

/-! Split IsArray into slot reads without invoking a handler. A
    revoked layer throws immediately, before the @@toStringTag read. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.OrdinaryTag
open Objects (Heap ObjectId)
open Objects.Arrays (Brands)
open Linear (Code effect machine fetch sequence effect_of_implements)
variable {S : Type}

def brand (b : Brands S) (i : ObjectId) : Nat → Linear.Code (Heap S) (Objects.Completion Bool)
  | 0 => .blocked "exhausted brand query"
  | fuel+1 =>
    .read fun h =>
    fetch (h.node i) fun _ =>
    if b.array h i then .done (.normal true)
    else match b.proxy h i with
      | .ordinary => .done (.normal false)
      | .revoked => .done .typeError
      | .live target _ => brand b target fuel

theorem brand_effect (b : Brands S) (i n h) :
    Linear.Query.Reads h (brand b i n) (Objects.Arrays.inspect b h i n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Linear.Query.Reads,brand,effect,Objects.Arrays.inspect]
    cases h.node i with
    | none => rfl
    | some o =>
      dsimp only [fetch]
      cases b.array h i with
      | true => rfl
      | false =>
        cases b.proxy h i with
        | live target => exact ih target
        | _ => rfl

open Objects.Tagging (Operations tagKey render builtin)
variable {ops : Operations S} {read : Reader S Empty Empty}

def display (ops : Operations S) (read : Reader S Empty Empty) (i : ObjectId) :
    Linear.Code (Heap S) (Objects.Completion Objects.Value) :=
  .read fun h =>
  (brand ops.brands i h.nodes.length).bind fun
    | .typeError => .done .typeError
    | .throwValue _ => .blocked "invalid brand query"
    | .normal b =>
      let base := builtin b (ops.slots h i)
      (read i tagKey (.object i)).bind fun answer =>
        .done (answer.map (render base))

theorem display_effect (ok : Reads machine ops read) (i h) :
    effect (display ops read i) h = Objects.Tagging.finish ops h i := by
  have first := brand_effect ops.brands i h.nodes.length h
  unfold Linear.Query.Reads at first
  rw [display,effect,sequence,first,Objects.Tagging.finish,Objects.Arrays.classify]
  cases Objects.Arrays.inspect ops.brands h i h.nodes.length with
  | none => rfl
  | some c =>
    cases c with
    | normal b =>
      dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      rw [sequence,effect_of_implements (ok i tagKey (.object i))]
      cases ops.get h i tagKey (.object i) with
      | none => rfl
      | some p => cases p; rfl
    | _ => rfl

end JsProof.Flow.OrdinaryTag
