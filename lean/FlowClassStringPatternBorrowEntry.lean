import FlowClassStringPatternBorrowHome

/-! The Number prototype branch first allocates the pattern and
    performs the explicit lastIndex update. The boxed branch installs
    the method on the very object produced by the wrapper code. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternBorrow.BorrowFlow
open Objects
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (Code V fire fires basic basic_effect)
open RegExpMatch.AccessFlow (path path_effect resolves check_effect checked assign assign_effect assigned)
open PrimitiveHome (key)
open Values (Text Number)

open StringPattern.PatternFlow (allocate allocate_iff)
open StringPatternCursor.CursorFlow (update write_iff)

def numberFrame (m : Method) (pat : RegExpSyntax.Literal) (pos : Option Nat) (n : Nat) :
    Code Frame :=
  (allocate pat).bind fun r =>
    (update false r.context.id [] (atIndex pos)).bind fun _ =>
      (expectTrue (roundedBits n)).bind fun _ =>
        (path numbers).bind fun _ =>
        (copy numberProto m).bind fun _ =>
          .done ⟨rounded n,numberProto,some r⟩

def boxFrame (m : Method) (x : Box) : Code Frame :=
  (path x.reads).bind fun _ =>
    (basic (.boxed (.datum (.flag x.value)))).bind fun
    | .object i => (copy i m).bind fun _ => .done ⟨.object i,i,none⟩
    | _ => .blocked "missing wrapper"

def setup (m : Method) : Input → Code Frame
  | .number pat pos n => numberFrame m pat pos n
  | .box x => boxFrame m x

theorem setup_iff {m x f h} :
    Flow.Runs machine (setup m x) initial f h ↔ Prepared m x f h := by
  constructor
  · intro run
    cases x with
    | number =>
      obtain ⟨_,_,made,rest⟩ := Flow.Runs.bind_iff.mp run
      obtain ⟨_,_,set,rest⟩ := Flow.Runs.bind_iff.mp rest
      obtain ⟨_,_,valid,awaitPath⟩ := Flow.Runs.bind_iff.mp rest
      obtain ⟨bits,rfl⟩ := (Confirms.test ..).run.mp valid
      obtain ⟨_,_,found,awaitCopy⟩ := Flow.Runs.bind_iff.mp awaitPath
      obtain ⟨hit,rfl⟩ := (path_effect ..).run.mp found
      obtain ⟨_,_,put,done⟩ := Flow.Runs.bind_iff.mp awaitCopy
      cases done
      exact .number (allocate_iff.mp made) (write_iff.mp set) (rounded_iff.mp bits)
        (resolves.mp hit) (copy_iff.mp put)
    | box =>
      obtain ⟨_,_,found,rest⟩ := Flow.Runs.bind_iff.mp run
      obtain ⟨hit,rfl⟩ := (path_effect ..).run.mp found
      obtain ⟨v,_,made,rest⟩ := Flow.Linear.joined.mp rest
      rw [basic_effect] at made
      cases v with
      | object i =>
        obtain ⟨_,_,put,done⟩ := Flow.Runs.bind_iff.mp rest
        cases done
        exact .box (resolves.mp hit) made (copy_iff.mp put)
      | _ => cases rest
  intro ok
  cases ok with
  | number made set bits found put =>
    exact .bind (allocate_iff.mpr made) (.bind (write_iff.mpr set)
      (.bind ((Confirms.test ..).run.mpr ⟨rounded_iff.mpr bits,rfl⟩)
        (.bind ((path_effect ..).run.mpr ⟨resolves.mpr found,rfl⟩)
          (.bind (copy_iff.mpr put) .done))))
  | box found made put =>
    refine .bind ((path_effect ..).run.mpr ⟨resolves.mpr found,rfl⟩) ?_
    refine Flow.Linear.joined.mpr ⟨_,_,(basic_effect ..).trans made,?_⟩
    exact .bind (copy_iff.mpr put) .done

end JsProof.Test262.StringPatternBorrow.BorrowFlow
