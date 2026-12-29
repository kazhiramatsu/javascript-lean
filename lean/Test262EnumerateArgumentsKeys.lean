import ObjectEnumerateForIn
import ObjectEnumerateOrdinary
import Test262ArgumentsRules

/-! Inspect arguments only after creating the actual frame. The
parameter map is untouched by these read-only operations. Neither
length nor callee is enumerable. The iterator key is a symbol. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.EnumerateArguments
open Objects Values DescriptorScripts
open Objects.Enumerate (ResultArray Enumerates)

def factory : Arrays.Factory State := ⟨some root,fun i s => {s with arrays := i::s.arrays}⟩

def ops := Objects.Enumerate.ordinary factory DescriptorScripts.invoke Assign.noBox

def keys (h : Store) (i : ObjectId) : Option (ObjectId × Store) := do
  let out ← Objects.Enumerate.run ops h (.enumerable .keys) (.object i)
  let .normal j := out.result | none
  return (j,out.heap)

def Keys (h : Store) (i j : ObjectId) (t : Store) : Prop :=
  ∃ out, Enumerates ops h (.enumerable .keys) (.object i) out ∧
    out.result = .normal j ∧ out.heap = t ∧ ResultArray ops out j

variable {h t : Store} {i j : ObjectId}

theorem enumerated (ok : keys h i = some (j,t)) : Keys h i j t := by
  unfold keys at ok
  obtain ⟨out,done,last⟩ := Assign.bind_some_iff.mp ok
  have run := Objects.Enumerate.run_iff.mp done
  cases eq : out.result with
  | normal =>
    rw [eq] at last
    cases last
    exact ⟨out,run,eq,rfl,run.array eq⟩
  | _ => rw [eq] at last; cases last

def atKey (h : Store) (i : ObjectId) (k : Key) :=
  Objects.get DescriptorScripts.invoke h i k (.object i) h.nodes.length

def member (h : Store) (src result : ObjectId) (n : Nat) : Option Store := do
  let (.normal (.primitive (.text k)),t) ← atKey h result (Assign.indexKey n) | none
  let some _ ← search t src (.string k) t.nodes.length | none
  return t

def Member (h : Store) (src result : ObjectId) (n : Nat) (t : Store) :=
  ∃ k hit, Objects.Get DescriptorScripts.invoke h result (Assign.indexKey n) (.object result)
    h.nodes.length (.normal (.primitive (.text k)),t) ∧
    Search t src (.string k) t.nodes.length (some hit)

theorem has {n} (ok : member h i j n = some t) : Member h i j n t := by
  unfold member at ok
  obtain ⟨⟨v,s⟩,read,more⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | normal value =>
    cases value with
    | primitive d =>
      cases d with
      | text k =>
        obtain ⟨hit,found,done⟩ := Assign.bind_some_iff.mp more
        cases hit with
        | none => cases done
        | some x =>
          cases done
          exact ⟨k,x,get_iff.mpr read,search_iff.mpr found⟩
      | _ => cases more
    | _ => cases more
  | _ => cases more

def members (src result : ObjectId) : Store → List Nat → Bool
  | _,[] => true
  | h,n::ns => (member h src result n).any fun t => members src result t ns

inductive Members (src result : ObjectId) : Store → List Nat → Prop where
  | done : Members src result s []
  | more : Member s src result n mid → Members src result mid ns → Members src result s (n::ns)

theorem all_members {ns} (ok : members i j h ns = true) : Members i j h ns := by
  induction ns generalizing h with
  | nil => exact .done
  | cons n ns ih =>
    rw [members] at ok
    cases found : member h i j n with
    | none => rw [found] at ok; cases ok
    | some t => rw [found] at ok; exact .more (has found) (ih ok)

def compared (left right : ObjectId) : ForIn.Body State := fun name h => do
  let (.normal a,s) ← atKey h left (.string name) | none
  let (.normal b,t) ← atKey s right (.string name) | none
  guard (Test262.Properties.same a b)
  return t

theorem comparison {name} (ok : compared i j name h = some t) :
    ∃ s a b, atKey h i (.string name) = some (.normal a,s) ∧
      atKey s j (.string name) = some (.normal b,t) ∧ Test262.Properties.same a b = true := by
  unfold compared at ok
  obtain ⟨⟨left,s⟩,first,last⟩ := Assign.bind_some_iff.mp ok
  cases left with
  | normal a =>
    obtain ⟨⟨right,u⟩,second,rest⟩ := Assign.bind_some_iff.mp last
    cases right with
    | normal b =>
      obtain ⟨same,eq⟩ := guard_then.mp rest
      cases eq
      exact ⟨s,a,b,first,second,same⟩
    | _ => cases rest
  | _ => cases last

end JsProof.Test262.EnumerateArguments
