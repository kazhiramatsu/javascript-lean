import Test262SmClassLabelsDeclare
import Test262SmClassLabelsQueries

/-!
Read the possibly inherited name before querying the own descriptor. Absence must yield undefined. Presence allocates a distinct descriptor and validates every branch-specific lookup against that fresh object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassLabels
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SmSuperSpread (cls)

open SmSuperDispatch (number)

open Objects.Iteration
open SmClassMembers (Entry Constructor Definition Body Defined define define_iff dataFn dataFn_iff held same endCheck)
open SmClassMembers (Closure)


def own (b : Bodies) (h : Store) (i : Nat) (c : Claim) : Option Store := do
  let (.normal desc,t) ← IntrinsicOwn.getOwnDescriptor h i 0 (key "name") | none
  if c.absent then
    guard (HarnessSelf.equal desc .undef)
    pure t
  else
    let .object j := desc | none
    let () ← performAll b t j c.plan
    pure t

inductive Inspected (b : Bodies) (h : Store) (i : Nat) (c : Claim) : Store → Prop
  | missing : c.absent = true → IntrinsicOwn.getOwnDescriptor h i 0 (key "name") = some (.normal .undef,h) →
      Inspected b h i c h
  | seen : c.absent = false → IntrinsicOwn.getOwnDescriptor h i 0 (key "name") = some (.normal (.object j),t) →
      (∀ x ∈ c.plan, Performed b t j x) → Inspected b h i c t

theorem own_iff {b h i c t} : own b h i c = some t ↔ Inspected b h i c t := by
  constructor
  · intro ok
    obtain ⟨⟨out,u⟩,hit,tail⟩ := unpack ok
    cases out with
    | normal v =>
      by_cases no : c.absent = true
      · dsimp only at tail
        rw [ite_eq_left no] at tail
        obtain ⟨_,check,done⟩ := unpack tail
        cases (HarnessSelf.same_iff _ _).mp (guarded check)
        obtain ⟨o,node,placed⟩ := unpack hit
        cases own : o.own (key "name") <;> rw [own] at placed <;> cases placed
        cases done
        exact .missing no (IntrinsicOwn.missing node own)
      · dsimp only at tail
        rw [ite_eq_right no] at tail
        cases v with
        | object j =>
          obtain ⟨⟨⟩,checked,done⟩ := unpack tail
          cases done
          exact .seen (Bool.eq_false_iff.mpr no) hit (all_iff.mp checked)
        | _ => cases tail
    | _ => cases tail
  · intro ok
    cases ok with
    | missing no own =>
      refine repack own ?_
      dsimp only
      rw [ite_eq_left no]
      rfl
    | seen yes owned checks =>
      refine repack owned ?_
      dsimp only
      rw [yes]
      exact repack (all_iff.mpr checks) rfl

theorem Inspected.fresh {b h i c t} (ok : Inspected b h i c t) (seen : c.absent = false) :
    ∃ o d j, h.node i = some o ∧ o.own (key "name") = some d ∧
      IntrinsicOwn.Fresh h t 0 j d ∧ j ≠ i ∧ ∀ x ∈ c.plan, Performed b t j x := by
  cases ok with
  | missing no => cases seen.symm.trans no
  | seen _ hit checks =>
    obtain ⟨o,node,done⟩ := unpack hit
    cases own : o.own (key "name") with
    | none => rw [own] at done;cases done
    | some d =>
      rw [own] at done
      cases done
      have made := IntrinsicOwn.created h 0 d
      exact ⟨o,d,_,node,own,made,made.distinct node,checks⟩

def examine (s : World) (c : Claim) : Option World := do
  let i ← lookup c.label s.labels
  let (.normal v,_) ← Objects.get (getters s.bodies) s.heap i (key "name")
    (.object i) s.heap.nodes.length | none
  guard (compare s.bodies v c.target)
  let t ← own s.bodies s.heap i c
  pure {s with heap:=t}

def Examined (s : World) (c : Claim) (u : World) :=
  ∃ i v t, lookup c.label s.labels = some i ∧
    Get (getters s.bodies) s.heap i (key "name") (.object i) s.heap.nodes.length (.normal v,s.heap) ∧
    Compared s.bodies v c.target ∧ Inspected s.bodies s.heap i c t ∧ u = {s with heap:=t}

theorem examine_iff {s c u} : examine s c = some u ↔ Examined s c u := by
  constructor
  · intro ok
    obtain ⟨_,ref,a⟩ := unpack ok
    obtain ⟨⟨out,_⟩,read,b⟩ := unpack a
    cases out with
    | normal v =>
      obtain ⟨_,gate,r⟩ := unpack b
      obtain ⟨_,descriptor,done⟩ := unpack r
      cases done
      have found := get_iff.mpr read
      cases read_only found
      exact ⟨_,v,_,ref,found,compare_iff.mp (guarded gate),own_iff.mp descriptor,rfl⟩
    | _ => cases b
  · rintro ⟨_,_,_,ref,read,check,own,rfl⟩
    exact repack ref (repack (get_iff.mp read) (repack (held (compare_iff.mpr check))
      (repack (own_iff.mpr own) rfl)))

end JsProof.Test262.SmClassLabels
