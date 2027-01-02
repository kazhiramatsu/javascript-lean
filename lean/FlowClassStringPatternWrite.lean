import FlowClassStringPatternPosition

/-! An exact binary64 encoding is weaker than the checker's size limit.
    Both schedules run the same lookup, position computation and Set.
    Only the admission check immediately preceding Set changes. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringPatternCursor.CursorFlow
open Objects
open Values (Text Number)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Linear.Query (Reads)
open StringScripts (World getter)
open StringScripts.StringFlow (Code V fire fires)
open StringPatternValues (Table Read last)
open StringPatternValues.ValueFlow (last_iff table table_iff read_exact commands rows_iff run_exact)
open RegExpExec (lastKey)
open RegExpMatch.AccessFlow (assign assign_effect assigned)

def encoded (n : Nat) : Bool := decide ((Number.ofNat n).finiteUnits = some (false,n*2^1074))

theorem encoded_iff {n} : encoded n = true ↔ Bits n := by
  rw [encoded,decide_eq_true_eq]
  rfl

def fits (bounded : Bool) (n : Nat) : Bool :=
  if bounded then decide (n ≤ 65535) else encoded n

theorem encoding {bounded n} (admitted : fits bounded n = true) : Bits n := by
  cases bounded with
  | false => exact encoded_iff.mp admitted
  | true =>
    have small : n ≤ 65535 := of_decide_eq_true admitted
    exact Number.natural_exact (Nat.le_trans small (by decide))

def update (bounded : Bool) (i : ObjectId) (s : Text) : Option Position → Code Nat
  | none => .done 0
  | some pos =>
    (select s pos).bind fun _ =>
      (position s pos).bind fun n =>
        (expectTrue (fits bounded n)).bind fun _ =>
          (assign i lastKey (indexValue n)).bind fun _ => .done n

theorem update_iff {bounded i s p h n t} :
    Flow.Runs machine (update bounded i s p) h n t ↔
      Written h i s p n t ∧ fits bounded n = true := by
  constructor
  · intro ran
    cases p with
    | none =>
      cases ran
      exact ⟨.fresh,by cases bounded <;> first | exact encoded_iff.mpr (Number.natural_exact (by decide)) | rfl⟩
    | some pos =>
      obtain ⟨_,u,first,rest⟩ := Flow.Runs.bind_iff.mp ran
      obtain ⟨j,v,read,tail⟩ := Flow.Runs.bind_iff.mp rest
      obtain ⟨value,rfl⟩ := position_iff.mp read
      obtain ⟨_,_,allowed,next⟩ := Flow.Runs.bind_iff.mp tail
      obtain ⟨limit,rfl⟩ := (Confirms.test ..).run.mp allowed
      obtain ⟨_,_,write,done⟩ := Flow.Runs.bind_iff.mp next
      cases done
      exact ⟨.explicit ((Flow.Linear.Commands.exact_run (select_effect ..)).mp first)
        value (encoding limit)
        (assigned.mp ((Flow.Linear.Commands.exact_run (assign_effect ..)).mp write)),limit⟩
  rintro ⟨written,limit⟩
  cases written with
  | fresh => exact .done
  | explicit member value _ written =>
    exact .bind ((Flow.Linear.Commands.exact_run (select_effect ..)).mpr member)
      (.bind (position_iff.mpr ⟨value,rfl⟩)
        (.bind ((Confirms.test ..).run.mpr ⟨limit,rfl⟩)
          (.bind ((Flow.Linear.Commands.exact_run (assign_effect ..)).mpr
            (assigned.mpr written)) .done)))

theorem write_iff {i s p h n t} :
    Flow.Runs machine (update false i s p) h n t ↔ Written h i s p n t := by
  rw [update_iff]
  refine ⟨And.left,fun done => ⟨done,?_⟩⟩
  cases done with
  | fresh => exact encoded_iff.mpr (Number.natural_exact (by decide))
  | explicit _ _ bits _ => exact encoded_iff.mpr bits

theorem update_exact {i s p h n t} :
    Flow.Runs machine (update true i s p) h n t ↔ put h i s p = some (n,t) := by
  rw [update_iff]
  constructor
  · rintro ⟨seen,limit⟩
    cases seen with
    | fresh => rfl
    | explicit member val _ write =>
      rw [put,member]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [eval_exact.mpr val]
      dsimp only [Option.bind_some]
      change decide (_ ≤ 65535) = true at limit
      rw [limit,assigned.mpr write]
      rfl
  intro hit
  refine ⟨written hit,?_⟩
  cases p with
  | none => cases hit; rfl
  | some pos =>
    obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨j,_,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,small,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,_,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact GeneratorMeta.guarded small

end JsProof.Test262.StringPatternCursor.CursorFlow
