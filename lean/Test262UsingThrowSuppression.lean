import Test262UsingThrowBody

/-!
Read the two SuppressedError wrappers in assertion order via ordinary Get and instanceof. Source constants are held in a fresh private environment, never as own properties of the Script global. Each cell is initialized once and is only read after initialization.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingThrow
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)

open ResourceStack (load load_iff Reads)
open ResourceEffect (wrapper matchesName matched Identical)
open UsingRun (Ticket Saved)

def setup (a : Bool) : Option Frame := do
  let k := UsingOrder.hint a
  let (id,h) := (ResourceEffect.realm k).allocate {}
  let h ← ResourceEffect.declare id ["error1","error2","error3"] h
  let h := if a then (ResourcePromise.fresh 11 h).2 else h
  let f ← ResourceEffect.errorClass ⟨{family:=k,scope:=id},h⟩
  let x ← ResourceEffect.initializeVar f "error1" .exception
  let y ← ResourceEffect.initializeVar x "error2" .exception
  ResourceEffect.initializeVar y "error3" .exception

def inspect (w : Work) (x y z : String) : Option World := do
  let k := w.env.family
  let (.error (.object i),h) ← UsingRun.dispose w.env k w.items w.prior w.heap | none
  wrapper .sync h i
  matchesName w.env h i "error" x
  let .object j ← load k h i "suppressed" | none
  guard (i ≠ j)
  wrapper .sync h j
  matchesName w.env h j "error" y
  matchesName w.env h j "suppressed" z
  return h

def Instance (h : World) (i : ObjectId) : Prop :=
  h.extra.errorData i = true ∧ ∃ o, h.node i = some o ∧ Prototypes.leads h o.prototype 39

theorem instance_of {h i} (ok : wrapper .sync h i = some ()) : Instance h i := by
  obtain ⟨marked,o,node,walk,_⟩ := ResourceEffect.ancestry ok
  exact ⟨marked,o,node,walk⟩

def Inspected (w : Work) (x y z : String) (h : World) : Prop :=
  ∃ i j, UsingRun.Disposed w.env w.env.family w.items w.prior w.heap
      (w.items.map Ticket.call) (.error (.object i),h) ∧
    i ≠ j ∧ Instance h i ∧ Instance h j ∧ Reads w.env.family h i "suppressed" (.object j) ∧
    Identical ⟨w.env,w.heap⟩ h i "error" x ∧ Identical ⟨w.env,w.heap⟩ h j "error" y ∧
    Identical ⟨w.env,w.heap⟩ h j "suppressed" z

theorem inspected {w x y z h} (ok : inspect w x y z = some h) : Inspected w x y z h := by
  obtain ⟨⟨r,t⟩,ran,rest⟩ := unpack ok
  cases r with
  | ok => cases rest
  | error err =>
    cases err <;> try cases rest; done
    obtain ⟨⟨⟩,outer,rest⟩ := unpack rest
    obtain ⟨⟨⟩,one,rest⟩ := unpack rest
    obtain ⟨obj,get,rest⟩ := unpack rest
    cases obj <;> try cases rest; done
    obtain ⟨_,neq,rest⟩ := unpack rest
    obtain ⟨⟨⟩,inner,rest⟩ := unpack rest
    obtain ⟨⟨⟩,two,rest⟩ := unpack rest
    obtain ⟨⟨⟩,three,last⟩ := unpack rest
    cases last
    exact ⟨_,_,UsingRun.disposed ran,gate.mp neq,instance_of outer,instance_of inner,
      load_iff.mp get,matched one,matched two,matched three⟩

/-- With no intervening heap changes, the leftmost registration supplies
    the outer error. The body error survives two layers of suppression. -/
theorem triple (first second body : V) (h : World) :
    let (j,t) := Resources.suppress 39 second body h
    let (i,u) := Resources.suppress 39 first (.object j) t
    Resources.combine 39 (.error body : Saved) (.error second,h) = (.error (.object j),t) ∧
    Resources.combine 39 (.error (.object j) : Saved) (.error first,t) = (.error (.object i),u) ∧
    i ≠ j ∧ u.node i = some (Resources.wrapper 39 first (.object j)) ∧
    u.node j = some (Resources.wrapper 39 second body) := by
  let j := (Resources.suppress 39 second body h).1
  let t := (Resources.suppress 39 second body h).2
  have one : t.node j = some (Resources.wrapper 39 second body) :=
    (Resources.suppressed 39 second body h).2.1
  have two := Resources.suppressed 39 first (.object j) t
  refine ⟨rfl,rfl,?_,two.2.1,(two.2.2.2.2.2.2.2.2 j _ one).1⟩
  intro eq
  change t.nodes.length = j at eq
  have prior := two.1
  rw [eq,one] at prior
  cases prior

end JsProof.Test262.UsingThrow
