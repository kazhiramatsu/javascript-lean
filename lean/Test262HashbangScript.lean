import Test262HashbangScriptLex
import Test262DirectivePrologue
import Test262WithCaptureControl

/-!
Read an entire raw test including executable bytes before the metadata. Hashbang text cannot supply a strict directive. The permitted empty with body uses the same ToObject and lexical restoration path as ordinary with statements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HashbangScript
open JsProof.Values (Text)
open JsProof.Test262.Runtime (Input Lexeme)
open WhiteLex (Tokens Token string take)
open Negative.Header (separator)
open JsProof.Objects.Assign (bind_some_iff)

open Objects
open WithCapture (State Action)

abbrev lex (source : String) : JsProof.Result Tokens :=
  match scan (bytes source) with
  | none => JsProof.reject "hashbang" "missing initial #! or unsupported Script token"
  | some ts => .ok ts

theorem lexed (ok : lex source = .ok ts) : Scanned (bytes source) ts := by
  unfold lex at ok
  cases step : scan (bytes source) with
  | none => rw [step] at ok;cases ok
  | some t => rw [step] at ok;cases ok;exact scanned step

inductive Program where
  | empty | block | wrapped
  deriving Repr, Lean.ToExpr

def parse : Tokens → Option Program
  | [] => some .empty
  | [⟨.lc,_,_⟩,⟨.rc,_,_⟩] => some .block
  | [⟨.word "with",_,_⟩,⟨.lp,_,_⟩,⟨.lc,_,_⟩,⟨.rc,_,_⟩,⟨.rp,_,_⟩,
     ⟨.lc,_,_⟩,⟨.rc,_,_⟩] => some .wrapped
  | _ => none

theorem unquoted (ok : parse ts = some p) :
    Directive.Prefix ts [] ts ∧ Directive.effective false [] = false := by
  refine ⟨.endBlock ?_,rfl⟩
  cases ts with
  | nil => rfl
  | cons t ts =>
    cases t with
    | mk atom line mode =>
      cases atom <;> first | rfl | cases ok

def fresh (proto : ObjectId) : Object := {prototype := some proto}

def after (proto : ObjectId) (s : State) : State :=
  {s with heap := (s.heap.allocate (fresh proto)).2}

/-- Scope creation retains the fresh object but restores the caller's
lexical chain on exit. Empty blocks introduce no bindings. -/
def run (strict : Bool) (proto : ObjectId) (p : Program) : Action := fun s => do
  match p with
  | .empty | .block => TryFlow.empty s
  | .wrapped =>
    guard (!strict)
    let (id,h) := s.heap.allocate (fresh proto)
    WithCapture.under (.object id) TryFlow.empty {s with heap := h}

theorem allocated (s : State) (proto : ObjectId) :
    let id := (s.heap.allocate (fresh proto)).1
    s.heap.node id = none ∧ (after proto s).heap.node id = some (fresh proto) ∧
    (after proto s).chain = s.chain ∧
    run false proto .wrapped s = some (.normal (some .undef),after proto s) ∧
    run true proto .wrapped s = none := by
  refine ⟨s.heap.allocate_fresh _,s.heap.node_allocate _,rfl,?_,rfl⟩
  exact WithCapture.under_object
    (id := (s.heap.allocate (fresh proto)).1) (body := TryFlow.empty) (s := after proto s)
    (r := .normal none)
    (t := ⟨.object (s.heap.allocate (fresh proto)).1 true::s.chain,(after proto s).heap⟩) rfl

def finish (strict : Bool) (proto : ObjectId) (p : Program) : Action := fun s =>
  (run strict proto p s).map (TryFlow.restore .undef)

def expected (p : Program) (proto : ObjectId) (s : State) : State :=
  match p with
  | .wrapped => after proto s
  | _ => s

theorem executed (p : Program) (proto : ObjectId) (s : State) :
    finish false proto p s = some (.normal (some .undef),expected p proto s) ∧
    (expected p proto s).chain = s.chain := by
  cases p with
  | empty | block => exact ⟨rfl,rfl⟩
  | wrapped =>
    exact ⟨congrArg (Option.map (TryFlow.restore .undef)) (allocated s proto).2.2.2.1,rfl⟩

def allowed (strict : Bool) (p : Program) : Bool :=
  ((finish strict 1 p (WithCapture.make [] [])).map
    (fun pair => decide (pair.1 = .normal (some .undef)))).getD false

def approved (p : Program) := allowed false p

def Pass (source : String) :=
  ∃ ts p, Scanned (bytes source) ts ∧ parse ts = some p ∧
    Directive.Prefix ts [] ts ∧ Directive.effective false [] = false ∧ approved p = true ∧
    ∀ proto s, finish false proto p s = some (.normal (some .undef),expected p proto s) ∧
      (expected p proto s).chain = s.chain

theorem verified {source : String} {ts p} (tokens : lex source = .ok ts)
    (parsed : parse ts = some p) (ok : approved p = true) : Pass source :=
  ⟨ts,p,lexed tokens,parsed,(unquoted parsed).1,(unquoted parsed).2,ok,executed p⟩

theorem Pass.replay (ok : Pass source) :
    ∃ after ts p, bytes source = '#'::'!'::after ∧
      WhiteLex.Scanned false (tail after) ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,scan,parsed,_,_,yes,_⟩ := ok
  obtain ⟨_,after,rest,eq,rfl,h⟩ := zero scan
  exact ⟨after,ts,p,eq,h,parsed,yes⟩

end JsProof.Test262.HashbangScript
