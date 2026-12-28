import ObjectRegExpSplit
import ObjectRegExpArrayResult

/-! Every normal return is precisely the fresh array allocated after
construction of the splitter. An IsArray assertion is justified by
this allocation, independently of the observed array contents. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpSplit
open RegExpMatches (allocate)
open RegExpArrayResult (tracked Classified)

variable {S : Type} {ops : Ops S} {h t : Heap S} {q : Request} {v : Value}
  {exec : RegExpExec.Ops S} {a b : State S}

theorem exit_array (done : Step exec q a (.exit (.normal v)) b) : v = .object q.array := by
  obtain ⟨⟨ans,u⟩,_,eq⟩ := done
  cases ans with
  | normal item => cases item <;> cases eq; rfl
  | _ => cases eq

theorem loop_array (done : PostTest.Within (Step exec q) n a (.normal v) b) :
    v = .object q.array := by
  induction n generalizing a with
  | zero => cases done
  | succ n ih =>
    cases done with
    | stop hit => exact exit_array hit
    | next _ rest => exact ih rest

theorem started_array (done : Started exec q n h (.normal v,t)) : v = .object q.array := by
  unfold Started at done
  split at done
  next => cases done;rfl
  next =>
    split at done
    next =>
      cases done with
      | @normal item _ _ _ result =>
        cases item with
        | some => rw [FinishedEmpty] at result;cases result;rfl
        | none =>
          rw [FinishedEmpty] at result
          obtain ⟨_,_,eq⟩ := result
          cases eq;rfl
    next =>
      obtain ⟨c,y,loop,eq⟩ := done
      cases eq
      exact loop_array loop

theorem restricted_array (done : Restricted ops s f m i lim h (.normal v,t)) :
    v = .object i := by
  unfold Restricted at done
  split at done
  · exact started_array done
  · cases done with
    | normal _ built => exact started_array built

def Origin (ops : Ops S) (h : Heap S) (receiver arg lim v : Value) (t : Heap S) :=
  let r := ops.realm
  ∃ rx s h₁ c h₂ raw h₃ f h₄ m h₅ i u, receiver = .object rx ∧
    Strings.Coerced r.strings h arg .string r.strings.codec.asText (.normal s,h₁) ∧
    SpeciesConstructor.Selected r.species h₁ rx (.normal c,h₂) ∧
    RegExpFlags.Accessed r.species.getter r.flagsGetter r.species.fuel h₂ rx
      Strings.Protocol.flags (.normal raw,h₃) ∧
    Strings.Coerced r.strings h₃ raw .string r.strings.codec.asText (.normal f,h₄) ∧
    r.construct h₄ c rx (sticky f) = some (.normal m,h₅) ∧
    allocate ops.prototype h₅ = (i,u) ∧ h₅.node i = none ∧
    u.node i = some (Arrays.build (some ops.prototype) 0 []) ∧ v = .object i ∧
    Restricted ops s f m i lim u (.normal v,t)

theorem origin (done : Applied ops h receiver arg lim (.normal v,t)) :
    Origin ops h receiver arg lim v t := by
  cases receiver with
  | primitive | symbol => cases done
  | object i =>
    cases done with
    | normal input selected =>
      cases selected with
      | normal ctor built =>
        cases built with
        | normal access text =>
          cases text with
          | normal flags made =>
            cases made with
            | normal construct allocated =>
              obtain ⟨j,u,alloc,free,own,completed⟩ := allocated
              exact ⟨i,_,_,_,_,_,_,_,_,_,_,j,u,rfl,input,ctor,access,flags,construct,alloc,
                free,own,restricted_array completed,completed⟩

theorem classified (done : Applied ops h receiver arg lim (.normal (.object i),t))
    (existsNode : t.node i = some obj) : Classified ops.prototype i t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,u,_,w,_,_,_,_,_,_,alloc,free,node,eq,_⟩ := origin done
  cases eq
  have whereAt : i = u.nodes.length := (congrArg Prod.fst alloc).symm
  subst i
  refine ⟨u,_,w,.empty,free,alloc,node,?_⟩
  have ordinary : (tracked u).Ordered t := by
    intro _ _ _ _ _ _ impossible
    cases impossible
  apply (Arrays.isArray_iff ordinary).mpr
  exact ⟨.array existsNode (Nat.beq_refl _),rfl⟩

end JsProof.Objects.RegExpSplit
