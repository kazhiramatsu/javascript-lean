import Test262RegExpCompilePropertiesBag
import ObjectDefinePropertiesNoCall

/-! Check every lookup under an aborting hook and prove that the
actual lookup returns the same value for any getter implementation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileProperties
open Objects
open Objects.Properties.NoCall (fail transfer_get)
open RegExpMatch (Lookup)
open RegExpRecompile (Machine)
open StringScripts (State World)
open RegExpCompileAlias (Current current located)

def test (h : World) (path : Lookup) :=
  match Objects.get fail h path.base path.key (.object path.base) 3 with
  | some (.normal value,_) => decide (value = path.value)
  | _ => false

def Read (h : World) (path : Lookup) :=
  ∀ call : Calls State, Get call h path.base path.key (.object path.base) 3 (.normal path.value,h)

theorem read (ok : test h path = true) : Read h path := by
  unfold test at ok
  cases hit : Objects.get fail h path.base path.key (.object path.base) 3 with
  | none => rw [hit] at ok;cases ok
  | some out =>
    obtain ⟨c,t⟩ := out
    rw [hit] at ok
    cases c with
    | normal v =>
      have eq : v = path.value := of_decide_eq_true ok
      obtain ⟨seen,found⟩ := get_iff.mpr hit
      have same : t = h := by
        have rd := read_iff.mp found.2
        cases seen with
        | none => cases rd;rfl
        | some value =>
          obtain ⟨_,d⟩ := value
          cases d with
          | data => cases rd;rfl
          | accessor k => cases k <;> cases rd <;> rfl
      cases same
      rw [eq] at hit
      exact fun call => transfer_get call hit
    | _ => cases ok

def reference (m : Machine) (name : String) : Option ObjectId := do
  let .object i ← current m name | none
  if test m.heap (RegExpBirth.lookup name i) then some i else none

def Reference (m : Machine) (name : String) (i : ObjectId) :=
  Current m name (.object i) ∧ Read m.heap (RegExpBirth.lookup name i)

theorem referenced (ok : reference m name = some i) : Reference m name i := by
  obtain ⟨v,hit,done⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | object =>
    dsimp only at done
    split at done
    next path => cases done;exact ⟨located hit,read path⟩
    next => cases done
  | _ => cases done

inductive Reads (h : World) : List Lookup → Prop where
  | done : Reads h []
  | next : Read h x → Reads h xs → Reads h (x :: xs)

theorem reads {xs : List Lookup} (ok : xs.all (test h) = true) : Reads h xs := by
  induction xs with
  | nil => exact .done
  | cons x xs ih =>
    rw [List.all_cons] at ok
    obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp ok
    exact .next (read one) (ih more)

end JsProof.Test262.RegExpCompileProperties
