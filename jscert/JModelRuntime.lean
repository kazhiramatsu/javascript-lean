import JModelPipeline
import Test262Runtime

/-!
Entry and effect semantics of a negative script. Keep the outcome in a
product with an arbitrary caller state. An abrupt exit unwinds the local
frame once and preserves the current globals. No suffix step is evaluated.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.RuntimeScript
open Test262 Test262.Runtime
open Flow (Plan System)
variable {W Q R : Type} {sys : System (Outcome × W) Q R} {s t : W}
  {a b c : Outcome} {strict : Bool} {ops : List Runtime.Op} {e : Error}
  {raw : String} {mode : Mode} {p : Runtime.Program} {fuel : Nat}

def steps (strict : Bool) : List Runtime.Op → Plan (Outcome × W) Q R Unit
  | [] => .read fun
    | (⟨_,none⟩,_) => .done ()
    | (⟨h,some err⟩,w) => .write (abrupt (unwind h) err,w) (.done ())
  | op :: rest => .read fun
    | (⟨h,some err⟩,w) => .write (abrupt (unwind h) err,w) (.done ())
    | (⟨h,none⟩,w) =>
      match step strict h op with
      | some after => .write (after,w) (steps strict rest)
      | none => .blocked "unsupported runtime opcode"

theorem steps_iff :
    Flow.Runs sys (steps strict ops) (a,s) () (b,t) ↔
      Runtime.Runs strict a ops b ∧ s = t := by
  rw [←execute_iff]
  induction ops generalizing a with
  | nil =>
    obtain ⟨state,_|err⟩ := a <;>
      simp only [steps,Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.done_iff,
        true_and,Prod.mk.injEq,execute,Option.some.injEq] <;> rfl
  | cons op rest ih =>
    obtain ⟨state,_|err⟩ := a
    · simp only [steps,Flow.Runs.read_iff,execute]
      cases eq : step strict state op with
      | none =>
        constructor
        · intro bad; cases bad
        · rintro ⟨bad,_⟩; cases bad
      | some after =>
        rw [Flow.Runs.write_iff]
        exact ih
    · simp only [steps,Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.done_iff,
        true_and,Prod.mk.injEq,execute,Option.some.injEq]

theorem chain_iff {xs ys : List Runtime.Op} :
    Runtime.Runs strict a (xs ++ ys) b ↔
      ∃ mid, Runtime.Runs strict a xs mid ∧ Runtime.Runs strict mid ys b := by
  induction xs generalizing a with
  | nil =>
    obtain ⟨h,_|err⟩ := a
    · constructor
      · exact fun run => ⟨_,.done,run⟩
      · rintro ⟨_,first,last⟩; cases first; exact last
    · constructor
      · intro run; cases run; exact ⟨_,.stop,.stop⟩
      · rintro ⟨_,first,last⟩; cases first; cases last; exact .stop
  | cons op rest ih =>
    constructor
    · intro run
      cases run with
      | stop => exact ⟨_,.stop,.stop⟩
      | next step tail =>
        obtain ⟨mid,first,last⟩ := ih.mp tail
        exact ⟨mid,.next step first,last⟩
    · rintro ⟨mid,first,last⟩
      cases first with
      | stop => cases last; exact .stop
      | next step tail => exact .next step (ih.mpr ⟨mid,tail,last⟩)

theorem sequence (xs ys : List Runtime.Op) :
    Flow.Runs sys (steps strict (xs ++ ys)) (a,s) () (b,t) ↔
    Flow.Runs sys ((steps strict xs).bind fun _ => steps strict ys) (a,s) () (b,t) := by
  rw [steps_iff,chain_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨mid,first,last⟩,rfl⟩
    exact ⟨(),(mid,s),steps_iff.mpr ⟨first,rfl⟩,steps_iff.mpr ⟨last,rfl⟩⟩
  · rintro ⟨_,⟨mid,w⟩,first,last⟩
    obtain ⟨h,u⟩ := steps_iff.mp first
    obtain ⟨g,v⟩ := steps_iff.mp last
    exact ⟨⟨mid,h,g⟩,u.trans v⟩

def readSource (mode : Mode) (text : String) (fuel : Nat) : Option Runtime.Program := do
  let bytes ← input mode.strictCode text
  let ts ← Lex.scan true fuel true bytes
  parse mode.rawCode ts

theorem read_iff :
    (∃ k, readSource mode raw k = some p) ↔
    ∃ ts, input mode.strictCode raw = some (Negative.bytes raw) ∧
      Lex.Scanned true true (Negative.bytes raw) ts ∧ parse mode.rawCode ts = some p ∧
      (p.globals.map Runtime.Binding.name).Nodup := by
  constructor
  · rintro ⟨k,ok⟩
    rw [readSource,input_eq] at ok
    change (Lex.scan true k true (Negative.bytes raw) >>= parse mode.rawCode) = some p at ok
    cases scan : Lex.scan true k true (Negative.bytes raw) with
    | none => rw [scan] at ok; cases ok
    | some ts =>
      rw [scan] at ok
      exact ⟨ts,input_eq _ _,Lex.scan_sound scan,ok,parse_unique ok⟩
  · rintro ⟨ts,header,tokens,parsed,_⟩
    obtain ⟨k,scan⟩ := tokens.covered
    refine ⟨k,?_⟩
    rw [readSource,header]
    change (Lex.scan true k true (Negative.bytes raw) >>= parse mode.rawCode) = some p
    rw [scan]; exact parsed

def program (mode : Mode) (text : String) (fuel : Nat) : Plan (Outcome × W) Q R Unit :=
  match readSource mode text fuel with
  | none => .blocked "unsupported input or insufficient lexical budget"
  | some ast => .read fun pair =>
    .write (instantiate ast.globals,pair.2) (steps mode.strictCode ast.body)

theorem finish_iff :
    (∃ k, Flow.Runs sys (program mode raw k) (a,s) () (b,t)) ↔
    Finishes mode raw b ∧ s = t := by
  constructor
  · rintro ⟨k,run⟩
    rw [program] at run
    cases dec : readSource mode raw k with
    | none => rw [dec] at run; cases run
    | some ast =>
      rw [dec,Flow.Runs.read_iff,Flow.Runs.write_iff,steps_iff] at run
      obtain ⟨ts,x,y,z,d⟩ := read_iff.mp ⟨k,dec⟩
      exact ⟨⟨ts,ast,x,y,z,d,run.1⟩,run.2⟩
  · rintro ⟨⟨ts,ast,x,y,z,d,hit⟩,rfl⟩
    obtain ⟨k,dec⟩ := (read_iff (mode := mode) (raw := raw) (p := ast)).mpr ⟨ts,x,y,z,d⟩
    refine ⟨k,?_⟩
    rw [program,dec,Flow.Runs.read_iff,Flow.Runs.write_iff,steps_iff]
    exact ⟨hit,rfl⟩

theorem throws_iff :
    Throws mode raw e ↔
      ∃ h k, Flow.Runs sys (program mode raw k) (a,s) () (abrupt h e,s) := by
  constructor
  · rintro ⟨h,hit⟩
    exact ⟨h,finish_iff.mpr ⟨hit,rfl⟩⟩
  · rintro ⟨h,run⟩
    exact ⟨h,(finish_iff.mp run).1⟩

end JsProof.JSCert.Registered.RuntimeScript
