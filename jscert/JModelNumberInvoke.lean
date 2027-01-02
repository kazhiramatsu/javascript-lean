import JModelNumberConversion

/-!
Separate method selection, digit bounds and rendering. Every successful
string comes with a valid mode and a spelling derivation. A failed
conversion cannot be hidden by a non-finite receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.NumberMethod
open Test262 Test262.NumberFormat Values
open ObjectBox (World State Brand put)
open GeneratorMeta (V key flag num)
open AssignmentProperty (Layout)
open Flow (Runs)
open Flow.Linear (Code machine fetch fetching insisting require require_iff)
variable {h t u z : World} {self param : V} {x : Option Number} {m : Method}
  {out : Reply} {converted : ConvertedValue} {arg : Argument} {req : Request}
  {cls : Option Layout} {cmd : NumberFormat.Command} {xs ys cs : List NumberFormat.Command}
def reply (m : Method) (x : Option Number) (arg : Argument) : Code World Reply :=
  fetch (NumberFormat.plan m x arg) fun mode => fetch (finish x mode) .done

theorem replied : Runs machine (reply m x arg) h out t ↔ Executes m x arg out ∧ h = t := by
  rw [reply,fetching,← invoke_iff,invoke]
  cases NumberFormat.plan m x arg with
  | none =>
    exact ⟨fun ⟨_,no,_⟩ => (nomatch no),fun ⟨no,_⟩ => nomatch no⟩
  | some k =>
    constructor
    · rintro ⟨_,eq,thenRun⟩
      cases eq
      obtain ⟨_,got,done⟩ := fetching.mp thenRun
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp done
      exact ⟨got,rfl⟩
    · rintro ⟨got,rfl⟩
      exact ⟨_,rfl,fetching.mpr ⟨_,got,.done⟩⟩

def applyTo (m : Method) (self param : V) (attempt : Code World ConvertedValue) :
    Code World Reply :=
  .read fun s =>
    let x := validReceiver s self
    (argument x param attempt).bind (reply m x)

theorem call_iff {ops : Handler} (model : Flow.Coercion.Models machine ops operations) :
    Runs machine (applyTo m self param (convert ops param)) h out t ↔ Called h m self param out t := by
  rw [applyTo,Runs.read_iff,Runs.bind_iff]
  constructor
  · rintro ⟨a,_,got,thenRun⟩
    obtain ⟨fin,rfl⟩ := replied.mp thenRun
    exact ⟨a,(argument_iff model).mp got,fin⟩
  · rintro ⟨a,got,fin⟩
    exact ⟨a,t,(argument_iff model).mpr got,replied.mpr ⟨fin,rfl⟩⟩

theorem refused (denied : validReceiver h self = none) (k : Code World ConvertedValue) :
    Runs machine (applyTo m self param k) h out t ↔ out = .error .typeError ∧ h = t := by
  rw [applyTo,Runs.read_iff]
  dsimp only
  rw [denied,skip (.inl rfl),Flow.Plan.bind,reply,NumberFormat.plan,fetch,finish,fetch,Runs.done_iff]
  exact and_congr eq_comm Iff.rfl

theorem conversion_error {n : Number} {e : Fault}
    (valid : validReceiver h self = some n) (supp : m ≠ .toString) (given : param ≠ .undef)
    {op : Code World ConvertedValue} (bad : Runs machine op h (.error e) t) :
    Runs machine (applyTo m self param op) h (.error e) t := by
  rw [applyTo,Runs.read_iff]
  dsimp only
  rw [valid,argument,ite_eq_right (fun why => why.elim (fun eq => nomatch eq) given),Runs.bind_iff]
  exact ⟨_,_,Runs.bind_iff.mpr ⟨_,_,bad,.done⟩,replied.mpr ⟨.abrupt (.abrupt supp),rfl⟩⟩

theorem string {s : Values.Text}
    (ran : Runs machine (applyTo m self param (convert hooks param)) h (.ok s) t) :
    ∃ n k a, validReceiver h self = some n ∧ Prepared h (some n) param a t ∧
      Planned m (some n) a (.ok k) ∧ k.Valid ∧ Spells k s n := by
  obtain ⟨a,ready,done⟩ := (call_iff hooks_ok).mp ran
  generalize eq : validReceiver h self = x at ready done
  cases done with
  | normal selected valid _ spelling => exact ⟨_,_,a,rfl,ready,selected,valid,spelling⟩

end JsProof.JSCert.Registered.NumberMethod
