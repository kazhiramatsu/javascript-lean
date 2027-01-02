import JModelImmutableMachine
import Test262BufferConversions

/-!
Resolve a table entry by decoding its literal, performing ToNumber,
and authenticating the optionally padded spelling under the requested
index semantics. Undefined numeric conversions cannot proceed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableConversionRow
open Test262 Test262.BufferConversions Objects Objects.Buffers Objects.Buffers.Lock
open AsyncMachine (Ends)
open Flow.Linear (Code effect)
open ImmutableMachine (action ask query)
variable {family : Family} {row : Row} {a : Resolved}

def resolve (family : Family) (row : Row) : Code Unit Resolved :=
  Flow.Linear.fetch row.raw.read fun d =>
    Flow.Linear.fetch (codec.asNumber (.primitive d)) fun
      | .normal n =>
        Flow.Linear.fetch (padding d) fun pad =>
          Flow.Linear.insist (valid family row.expected n && same n pad) (.done ⟨d,n,pad⟩)
      | _ => .blocked "abrupt ToNumber"

theorem effect_eq :
    effect (resolve family row) () = (BufferConversions.resolve family row).map (fun r => (r,())) := by
  rw [resolve,BufferConversions.resolve]
  cases row.raw.read with
  | none => rfl
  | some d =>
    dsimp only [Flow.Linear.fetch]
    cases codec.asNumber (.primitive d) with
    | none => rfl
    | some result =>
      cases result with
      | normal n =>
        dsimp only [Flow.Linear.fetch]
        cases padding d with
        | none => rfl
        | some pad =>
          dsimp only
          cases valid family row.expected n && same n pad <;> rfl
      | _ => rfl

theorem resolved : Ends (resolve family row) () a () ↔ ResolvedBy family row a := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,effect_eq,← resolve_iff]
  cases BufferConversions.resolve family row with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
  | some x =>
    change some (x,()) = some (a,()) ↔ _
    rw [Option.some.injEq,Prod.mk.injEq,Option.some.injEq,and_iff_left rfl]

def number (x : Arg) (side : Side) : Code Trace (Objects.Completion Values.Number) :=
  .action (fun h => x.number side h) "argument conversion"

theorem observed (h : Ends (resolve family row) () a ()) (used : Uses a x f)
    (side : Side) (s : Trace) : Ends (number x side) s (.normal a.value) (f.after side s) :=
  action.mpr ((resolved.mp h).obtained used side s)

end JsProof.JSCert.Registered.ImmutableConversionRow
