import ObjectIntlLegacyMatchArgs
import Test262Reflexivity

/-!
Construct testIntl.js's null-prototype defaults record from the
first reset. Every store is a successful ordinary Set creating a new
own data property. Static input aliases share the actual slot reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LegacyMatch
open RegExpLegacyAccess (World Convert)
variable {S : Type}

def entry (s : S) (o : Object) := (initial s).setNode 1 o

def save : Object → List Property → Object
  | o,[] => o
  | o,p::ps => save (o.put (key p) (.fresh (answer p))) ps

def writable : Object → List Property → Bool
  | _,[] => true
  | o,p::ps => (o.own (key p)).isNone && writable (o.put (key p) (.fresh (answer p))) ps

theorem fresh : writable {} labels = true := by kernel_rfl
theorem finished : save {} labels = snapshot := by kernel_rfl

theorem accessed (s : S) (o : Object) (cast : Convert S) (p : Property) :
    Read (entry s o) cast 0 p := by
  have root : (entry s o).node 0 = some (RegExpLegacyAccess.constructor none) := rfl
  cases p with
  | none =>
    exact ⟨none,.missing root rfl rfl,.absent⟩
  | some n =>
    have read := RegExpLegacyAccess.ordinary_get (cast:=cast) (r:=.object 0)
      (RegExpLegacyAccess.from_home root n)
    have empty : (entry s o).extra.slots n.slot = some [] := rfl
    rw [RegExpLegacyAccess.read,ite_eq_left rfl,empty] at read
    exact read

inductive Saved (cast : Convert S) : World S → List Property → World S → Prop where
  | done : Saved cast h [] h
  | step : Read h cast 0 p →
    Set (RegExpLegacyAccess.call 0 cast) h 1 (key p) (answer p) (.object 1) 1 (.normal true,t) →
    Saved cast t ps u → Saved cast h (p::ps) u

theorem saving {o : Object} (null : o.prototype = none) (openForWrites : o.extensible = true)
    {ps} (allowed : writable o ps = true) (cast : Convert S) (s : S) :
    Saved cast (entry s o) ps (entry s (save o ps)) := by
  induction ps generalizing o with
  | nil => exact .done
  | cons p ps ih =>
    rw [writable,Bool.and_eq_true] at allowed
    have unused : o.own (key p) = none := by
      cases eq : o.own (key p) with
      | none => rfl
      | some _ => rw [eq] at allowed;cases allowed.1
    let next := o.put (key p) (.fresh (answer p))
    have here : (entry s o).node 1 = some o := rfl
    have step : (entry s o).setNode 1 next = entry s next := rfl
    refine .step (accessed s o cast p) ?_ (ih (o:=next) null openForWrites allowed.2)
    rw [← step]
    exact ⟨none,.missing here unused null,.absent (.create here unused openForWrites)⟩

theorem savedAll (s : S) (cast : Convert S) :
    Saved cast (entry s {}) labels (initial s) := by
  have ok := saving rfl rfl fresh cast s
  rw [finished] at ok
  exact ok

end JsProof.Objects.Intl.LegacyMatch
