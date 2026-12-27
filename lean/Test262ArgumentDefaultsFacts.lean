import Test262ArgumentDefaults

/-!
All bound parameter values are installed, with no alias introduced on a
later step. The hidden generator-start boundary does not invoke the body.
The postcondition compares precisely the Number 1 from one counted body.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArgumentDefaults
open Values Objects

open DescriptorScripts (bindName)
open ArgumentScripts (parameters)

theorem binding_here (h : Store) (x : String) (v : Val) :
    DescriptorScripts.lookup (bindName h x v) x = some v := by
  change ((x,v) :: h.extra.locals).lookup x = some v
  have yes : (x == x) = true := by
    change decide (x = x) = true
    exact decide_eq_true rfl
  rw [List.lookup_cons,yes]

theorem binding_other (h : Store) (x y : String) (v : Val) (different : x ≠ y) :
    DescriptorScripts.lookup (bindName h y v) x = DescriptorScripts.lookup h x := by
  change ((y,v) :: h.extra.locals).lookup x = h.extra.locals.lookup x
  rw [List.lookup_cons]
  cases same : (x == y) with
  | false => rfl
  | true =>
    change decide (x = y) = true at same
    exact False.elim (different (of_decide_eq_true same))

theorem skipped (h : Store) (xs : List String) (vs : List Val) {x} (fresh : x ∉ xs) :
    DescriptorScripts.lookup (parameters h xs vs) x = DescriptorScripts.lookup h x := by
  induction xs generalizing h vs with
  | nil => rfl
  | cons y ys ih =>
    rw [parameters,ih _ _ (fun found => fresh (.tail _ found))]
    apply binding_other
    intro same
    cases same
    exact fresh (.head _)

theorem installed (h : Store) (xs : List String) (vs : List Val)
    (unique : xs.Nodup) {x v} (pair : (x,v) ∈ xs.zip vs) :
    DescriptorScripts.lookup (parameters h xs vs) x = some v := by
  induction xs generalizing h vs with
  | nil => cases pair
  | cons y ys ih =>
    cases unique with
    | cons absent more =>
      cases vs with
      | nil => cases pair
      | cons w ws =>
        rw [parameters]
        cases pair with
        | head =>
          rw [skipped _ _ _ (fun mem => absent _ mem rfl)]
          exact binding_here ..
        | tail _ tail => exact ih _ _ more tail

theorem Entered.parameter {p m} (entry : Entered p m) (valid : p.valid = true)
    {x v} (pair : (x,v) ∈ p.names.zip p.bound) : DescriptorScripts.lookup m.heap x = some v := by
  have distinct := (Program.conditions valid).1
  rw [Program.bindings] at distinct
  obtain ⟨_,_,_,_,rfl⟩ := entry
  exact installed _ _ _ distinct.tail.tail.tail pair

theorem Entered.argument_object {p m} (entry : Entered p m) (valid : p.valid = true) :
    DescriptorScripts.lookup m.heap "arguments" = some (.object m.id) := by
  have distinct := (Program.conditions valid).1
  rw [Program.bindings] at distinct
  obtain ⟨_,i,h,_,rfl⟩ := entry
  have fresh : "arguments" ∉ p.names := by
    intro same
    cases distinct with
    | cons absent _ => exact absent _ (.tail _ (.tail _ same)) rfl
  let base := ArgumentScripts.installMethods true (bindName h p.counter (number 0)) i
  exact (skipped (bindName base "arguments" (.object i)) p.names p.bound fresh).trans
    (binding_here base "arguments" (.object i))

theorem Completed.entered {p strict r} (done : Completed p strict r) : Entered p r.entry := by
  obtain ⟨_,launch,resume⟩ := done.start
  exact (launch.delivered resume).1

theorem Completed.unmapped {p strict r} (done : Completed p strict r) :
    r.entry.links = [] ∧ r.body.links = [] ∧ r.bumped.links = [] ∧ r.final.links = [] := by
  have independent := done.entered.unmapped
  have after := done.body.unmapped independent
  have updated := no_links done.bump after
  exact ⟨independent,after,updated,no_links done.post updated⟩

theorem Completed.identity {p strict r} (done : Completed p strict r) :
    r.final.id = r.entry.id := by
  exact done.post.identity.trans (done.bump.identity.trans done.body.machine.identity)

theorem Completed.counted {p strict r} (done : Completed p strict r) :
    r.bumped.heap = bindName r.body.heap p.counter (number 1) ∧
    r.final.heap = r.bumped.heap ∧ number p.expectedCount = number 1 := by
  obtain ⟨_,independent,noLinks,_⟩ := done.unmapped
  have changed := assigned (x := p.counter) (v := .whole false 1) done.bump independent
  have tested := compared (lhs := .name p.counter) (v := .whole false p.expectedCount)
    done.post noLinks
  refine ⟨changed,?_⟩
  rw [DescriptorScripts.eval,changed,binding_here] at tested
  have eq : some (Objects.Completion.normal (number 1),r.bumped.heap) =
      some (.normal (number p.expectedCount),r.final.heap) := by
    rw [changed]
    exact tested
  obtain ⟨value,heap⟩ := Prod.mk.inj (Option.some.inj eq)
  exact ⟨heap.symm,(Objects.Completion.normal.inj value).symm⟩

theorem Pass.effects {strict s} (ok : Pass strict s) :
    ∃ ts p r, LexedWith lexAll strict s ts ∧ parse ts = some p ∧
      p.nonSimple = true ∧ Completed p strict r ∧ r.entry.links = [] ∧
      r.final.links = [] ∧ r.final.id = r.entry.id ∧ number p.expectedCount = number 1 := by
  obtain ⟨ts,p,lexed,read,valid,_,r,done⟩ := ok
  exact ⟨ts,p,r,lexed,read,(Program.conditions valid).2.1,done,done.unmapped.1,
    done.unmapped.2.2.2,done.identity,done.counted.2.2⟩
end JsProof.Test262.ArgumentDefaults
