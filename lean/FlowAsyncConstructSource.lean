import FlowAsyncConstructEnter
import Test262AsyncConstructStartRules

/-!
Run the two separate parse goals before checking the combined function.
The same parameter restriction is observed at the immediate constructor
and inside the generator, where the exception becomes a rejection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncConstructComposition
open AsyncConstruct
open Values (Text Datum)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

abbrev Client := AsyncConstruct.Program
abbrev Batch := Actor × List AsyncConstruct.Op

def compileSource (args : List Text) : Code World Product :=
  let parts := partition args
  .read fun _ => fetch (tokenize parts.1) fun names =>
    fetch (formals names) fun parameters =>
      .read fun _ => fetch (tokenize (10 :: (parts.2 ++ [10]))) fun tokens =>
        fetch (body tokens) fun parsed => fetch (assemble parameters parsed) .done

theorem compile_eq (args w) :
    effect (compileSource args) w = (compile args).map (fun x => (x,w)) := by
  rw [compileSource,effect,compile]
  dsimp only
  cases tokenize (partition args).1 with
  | none => rfl
  | some names =>
    dsimp only [fetch,Bind.bind,Option.bind]
    cases formals names with
    | none => rfl
    | some parameters =>
      cases tokenize (10 :: ((partition args).2 ++ [10])) with
      | none => rfl
      | some tokens =>
        dsimp only [fetch,Bind.bind,Option.bind]
        cases body tokens with
        | none => rfl
        | some parsed =>
          dsimp only [fetch,Bind.bind,Option.bind]
          cases assemble parameters parsed <;> rfl

def construct (entry : Entry) (args : List Text) : Code World Product :=
  .read fun _ => fetch ctor fun c =>
    fetch (guard (c = GeneratorMeta.generatorCtor ∧ allowed entry = true)) fun _ =>
      compileSource args

theorem construct_eq (entry args w) :
    effect (construct entry args) w = (create entry args).map (fun x => (x,w)) := by
  rw [call_or_construct]
  cases entry <;> exact compile_eq _ _

def restrict (e : Example) : Code World Feature :=
  (construct .call e.accepted).bind fun
    | .assignment a =>
      (construct .call e.immediate).bind fun
        | .syntaxError b =>
          fetch (guard (a = b ∧ throwsCorrect = true)) fun _ =>
            (construct .call e.rejected).bind fun
              | .syntaxError c => fetch (guard (a = c)) fun _ => .done a
              | _ => .blocked "expected rejection"
        | _ => .blocked "expected synchronous syntax error"
    | _ => .blocked "expected assignment"

theorem restrict_eq (e w) :
    effect (restrict e) w = (attempt e).map (fun x => (x,w)) := by
  rw [restrict,Flow.Linear.sequence,construct_eq,attempt]
  rcases create .call e.accepted with _|(_|a|_|_) <;> try rfl
  dsimp only [Bind.bind,Option.bind,Option.map]
  rw [Flow.Linear.sequence,construct_eq]
  rcases create .call e.immediate with _|(_|_|_|b) <;> try rfl
  dsimp only [Bind.bind,Option.bind,Option.map]
  cases (guard (a = b ∧ throwsCorrect = true) : Option Unit) with
  | none => rfl
  | some =>
    dsimp only [fetch,Bind.bind,Option.bind]
    rw [Flow.Linear.sequence,construct_eq]
    rcases create .call e.rejected with _|(_|_|_|c) <;> try rfl
    dsimp only [Bind.bind,Option.bind,Option.map]
    cases (guard (a = c) : Option Unit) <;> rfl

theorem restriction {e w f t} :
    Runs machine (restrict e) w f t ↔ Restriction e f ∧ w = t := by
  rw [Flow.Linear.runs_iff,restrict_eq,← attempt_iff]
  cases attempt e with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩
  | some => rw [Option.map_some,Option.some.injEq,Prod.mk.injEq,Option.some.injEq]

end JsProof.Test262.AsyncConstructComposition
