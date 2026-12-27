import Test262ObjectTagRun
import ObjectTagBound

/-!
Resolve the actual method and receiver, then derive one tag computation.
The trace records the result and all callback effects in their original
order. No unrelated heap or prior successful run can supply the answer.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectTag
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (Brand)
open ObjectLineage (globalId objectParent functionParent)
open Tagging (Slots tagKey)
variable {h t : World} {a : Call} {v : V} {r : Objects.Completion V} {e : Term}

def Call.Invoked (a : Call) (h : World) (r : Objects.Completion V) (t : World) : Prop :=
  ∃ receiver start last, a.inputs h = some (receiver,start) ∧
    Tagging.Sufficient ops start receiver ∧ Tagging.Describes ops start receiver (r,last) ∧
    t = record last (.tag receiver r)

theorem call_iff : a.run h = some (r,t) ↔ a.Invoked h r t := by
  rw [Call.run]
  constructor
  · intro ok
    obtain ⟨⟨receiver,start⟩,input,ok⟩ := unpack ok
    obtain ⟨⟨result,last⟩,ran,ok⟩ := unpack ok
    cases ok
    exact ⟨receiver,start,last,input,Tagging.enough ran,Tagging.sound ran,rfl⟩
  · rintro ⟨receiver,start,last,input,budget,ran,rfl⟩
    exact repack input (repack (Tagging.replay budget ran) rfl)

def Term.Result (h : World) (e : Term) (v : V) (t : World) : Prop :=
  match e with
  | .invoke action => action.Invoked h (.normal v) t
  | .value expr => evaluate h expr = some (v,t)
  | .hasPrototype => ownPrototype h = some v ∧ t = h

theorem term_iff : e.normal h = some (v,t) ↔ e.Result h v t := by
  cases e with
  | value => exact Iff.rfl
  | hasPrototype =>
    rw [Term.normal,Term.Result]
    constructor
    · intro ok
      obtain ⟨w,found,ok⟩ := unpack ok
      cases ok
      exact ⟨found,rfl⟩
    · rintro ⟨hit,rfl⟩; exact repack hit rfl
  | invoke action =>
    rw [Term.normal,Term.Result]
    constructor
    · intro ok
      obtain ⟨⟨result,u⟩,ran,ok⟩ := unpack ok
      cases result with
      | normal => cases ok; exact call_iff.mp ran
      | _ => cases ok
    · intro ran; exact repack (call_iff.mpr ran) rfl

theorem invoked_unique {r' : Objects.Completion V} {t' : World}
    (first : a.Invoked h r t) (second : a.Invoked h r' t') : (r,t) = (r',t') :=
  Option.some.inj ((call_iff.mpr first).symm.trans (call_iff.mpr second))

theorem tag_read {out : Response} (seen : Tagging.Describes ops h v out)
    (nonNull : ¬ Lineage.Nullish v) :
    ∃ i u, Lineage.coerce realm h v = some (.normal i,u) ∧
      ((Arrays.Classifies brands u (.object i) .typeError ∧ out = (.typeError,u)) ∨
        ∃ array observed, Arrays.Classifies brands u (.object i) (.normal array) ∧
          Tagging.Reads hooks call tagKey (.object i) u i u.nodes.length observed ∧
          out = observed.map (Tagging.render (Tagging.builtin array (shape u i).slots))) := by
  cases seen with
  | undef => exact False.elim (nonNull (.inl rfl))
  | null => exact False.elim (nonNull (.inr rfl))
  | revoked boxed revoked => exact ⟨_,_,boxed,.inl ⟨revoked,rfl⟩⟩
  | read boxed classified got =>
    exact ⟨_,_,boxed,.inr ⟨_,_,classified,Tagging.read_iff.mp got,rfl⟩⟩

theorem normal_tag {s : Text} (seen : Tagging.Describes ops h v (.normal (.primitive (.text s)),t))
    (nonNull : ¬ Lineage.Nullish v) :
    ∃ i u array tag, Lineage.coerce realm h v = some (.normal i,u) ∧
      Arrays.Classifies brands u (.object i) (.normal array) ∧
      Tagging.Reads hooks call tagKey (.object i) u i u.nodes.length (.normal tag,t) ∧
      Tagging.render (Tagging.builtin array (shape u i).slots) tag = .primitive (.text s) := by
  obtain ⟨i,u,boxed,dead|read⟩ := tag_read seen nonNull
  · cases dead.2
  obtain ⟨array,⟨out,r⟩,classified,access,result⟩ := read
  cases out with
  | normal tag =>
    refine ⟨i,u,array,tag,boxed,classified,?_,?_⟩
    · have eq : t = r := congrArg Prod.snd result
      cases eq
      exact access
    · exact Objects.Completion.normal.inj (congrArg Prod.fst result).symm
  | _ => cases result
end JsProof.Test262.ObjectTag
