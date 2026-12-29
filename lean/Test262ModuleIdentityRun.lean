import Test262ModuleIdentitySyntax
import Test262ModuleDeferred
import Test262AsyncPromise

/-!
Deferred namespace binding is allocated during the bridge's
instantiation. The root first imports the eager binding and then uses
two deferred bindings. The bridge forwards its existing binding. The
dynamic import returns through an await reaction. Resolution cannot
assimilate this namespace as a thenable or evaluate its body again.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ModuleIdentity

def address (r : Modules.Request) : Address := ⟨r.name,r.deferred⟩

def reaction (n : Nat) : Option (List (Async.Job Unit)) := do
  let s ← ({} : Async.State Unit).alloc.subscribe 0 ()
  return (← s.settle 0 (.fulfilled (.object n))).queue

theorem delivered (n) : reaction n = some [((),.fulfilled (.object n))] := rfl

theorem no_assimilation (m : ModuleDeferred.Linked σ) (s : ModuleDeferred.Cell σ) :
    ModuleDeferred.get m (.name "then") s = (.ok ModuleLive.undef,s) :=
  (ModuleDeferred.then_absent m s).1

structure Observed where
  first : Nat
  second : Nat
  exported : Nat
  dynamic : Nat
  eager : Nat
  deriving Repr, DecidableEq

def Observed.assertions (o : Observed) : List Bool :=
  [decide (o.first = o.second), decide (o.first = o.exported),
   decide (o.first = o.dynamic), decide (o.first = o.eager)]

def finish (first second bridge eager dynamic : Nat) (s : Pool) :
    Option (Observed × Pool) := do
  let [((),.fulfilled (.object res))] ← reaction dynamic | none
  return (⟨first,second,bridge,res,eager⟩,s)

def run (s : Pool) (bridge eager first second dynamic : Address) :
    Option (Observed × Pool) :=
  let a := s.get bridge
  let b := a.2.get eager
  let c := b.2.get first
  let d := c.2.get second
  let e := d.2.get dynamic
  finish c.1 d.1 a.1 b.1 e.1 e.2

def Program.exec (p : Program) (s : Pool) :=
  run s ⟨p.bridge.owner,true⟩ (address p.entry.eager.request)
    (address p.entry.first.request) (address p.entry.second.request)
    (address p.entry.dynamic.request)

theorem unchanged (s : Pool) (k : Address) {i} (hit : s.lookup k = some i) :
    s.get k = (i,s) := by rw [Pool.get,hit]

theorem reuse {s : Pool} (ok : Valid s) (name : String) :
    let d : Address := ⟨name,true⟩
    let e : Address := ⟨name,false⟩
    ∃ obs last, run s d e d d d = some (obs,last) ∧
      Valid last ∧ Extends s last ∧ last.lookup d = some obs.first ∧
      last.lookup e = some obs.eager ∧ obs.assertions = [true,true,true,false] := by
  intro d e
  let c := (s.get d).1
  let u := (s.get d).2
  let v := (u.get e).2
  have hit : v.lookup d = some c := retains u e (allocated s d)
  have ne : c ≠ (u.get e).1 := by
    intro eq
    have h : d = e := (same_iff ok d e).mp eq
    have impossible : true = false := congrArg Address.deferred h
    contradiction
  refine ⟨⟨c,c,c,c,(u.get e).1⟩,v,?_,preserved (preserved ok d) e,
    fun h => retains u e (retains s d h),hit,allocated u e,?_⟩
  · unfold run
    have eq := unchanged v d hit
    dsimp only [v,u,c] at eq
    simp only [eq]
    rfl
  · change [decide (c = c),decide (c = c),decide (c = c),decide (c = (u.get e).1)] = _
    rw [decide_eq_true (Eq.refl c),decide_eq_false ne]

end JsProof.Test262.ModuleIdentity
