import JModelStmtEntry

/-!
Produce the actual completion of the second statement. A comma
expression discards the closure value while retaining the allocation.
The bindings case reads b in the initialized environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.PairRun
open Test262 Test262.StatementPair
open GeneratorMeta (V num key str unpack repack)
open Flow (Runs)
open Flow.Linear (Code machine effect fetch fetching require require_iff)
variable {s t u w : StatementPair.Frame} {p : StatementPair.Program}
  {place : Place} {head : StatementPair.Head} {tail : StatementPair.Last}
  {slot value : Option V} {strict : Bool} {src input : String}

def groupCode (place : Place) (n : Nat) : Code StatementPair.Frame (Option V) :=
  .read fun s =>
    fetch (s.env.initialize (key "a") .undef) fun a =>
    fetch (a.initialize (key "b") (num n)) fun b =>
    fetch (b.initialize (key "c") .undef) fun c =>
    .write {s with env := c} <| .read fun t =>
      fetch (t.env.read place.goal (key "b")) fun v => .done (some v)

theorem group_iff {n : Nat} :
    Runs machine (groupCode place n) s slot t ↔
    StatementPair.Last.run place s (.bindings n) = some (slot,t) := by
  rw [groupCode,Runs.read_iff,fetching,StatementPair.Last.run]
  constructor
  · rintro ⟨a,initA,more⟩
    obtain ⟨b,initB,more⟩ := fetching.mp more
    obtain ⟨c,initC,more⟩ := fetching.mp more
    obtain ⟨v,get,done⟩ := fetching.mp (Runs.read_iff.mp (Runs.write_iff.mp more))
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp done
    exact repack (x := {s with env := c})
      (repack initA (repack initB (repack initC rfl))) (repack get rfl)
  · intro ok
    obtain ⟨after,bindings,ok⟩ := unpack ok
    obtain ⟨_,get,done⟩ := unpack ok
    cases done
    obtain ⟨_,initA,bindings⟩ := unpack bindings
    obtain ⟨_,initB,bindings⟩ := unpack bindings
    obtain ⟨_,initC,bindings⟩ := unpack bindings
    cases bindings
    exact ⟨_,initA,fetching.mpr ⟨_,initB,fetching.mpr
      ⟨_,initC,.write (.read (fetching.mpr ⟨_,get,.done⟩))⟩⟩⟩

def arrow (block : Bool) (n : Nat) : Code StatementPair.Frame V :=
  .read fun s => .write (allocate block n s).2 (.done (allocate block n s).1)

def last (place : Place) : StatementPair.Last → Code StatementPair.Frame (Option V)
  | .block => .done none
  | .labelled n => .done (some (num n))
  | .array item => .read fun s => fetch (ArrowBindings.array s.heap (Last.elements item)) fun (i,h) =>
    .write {s with heap := h} (.done (some (.object i)))
  | .arrow block n => (arrow block n).bind fun f => .done (some f)
  | .comma n m => (arrow false n).bind fun _ => .done (some (num m))
  | .bindings n => groupCode place n

theorem last_iff : Runs machine (last place tail) s slot t ↔
    StatementPair.Last.run place s tail = some (slot,t) := by
  cases tail with
  | bindings => exact group_iff
  | array item =>
    rw [last,Runs.read_iff,fetching,StatementPair.Last.run]
    constructor
    · rintro ⟨⟨i,h⟩,made,done⟩
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp (Runs.write_iff.mp done)
      exact repack made rfl
    · intro ok
      obtain ⟨⟨i,h⟩,made,done⟩ := unpack ok
      cases done
      exact ⟨_,made,.write .done⟩
  | _ => exact Flow.Linear.runs_iff

theorem produced : Runs machine (last place tail) s slot t ↔ Produces s tail slot t :=
  last_iff.trans produces_iff

end JsProof.JSCert.Registered.PairRun
