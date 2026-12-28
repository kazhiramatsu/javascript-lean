import Test262WhileLabelCounter

/-!
A labelled inner loop must deliver its actual completion to the surrounding block. Its total summary is proved equivalent to an execution for every input state. A target other than the nearest or inner label remains abrupt.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WhileLabel
open WhileLoop (Order Code Execution)
open ForOf (Scalar Exit)
open ClassicFor (Final)
open ClassicForLabel (Target discharge)
open JsProof.Values (Text)

inductive Field where
  | outerBefore | innerBefore | innerAfter | outerAfter
  deriving DecidableEq

structure Store where
  a : Scalar := .undef
  b : Scalar := .undef
  c : Scalar := .undef
  d : Scalar := .undef
  writes : List Field := []
  deriving DecidableEq

def put (s : Store) (f : Field) (v : Scalar) : Store :=
  let next := {s with writes := s.writes ++ [f]}
  match f with
  | .outerBefore => {next with a := v}
  | .innerBefore => {next with b := v}
  | .innerAfter => {next with c := v}
  | .outerAfter => {next with d := v}

abbrev Command := Store → Exit × Store

def sequence (left : Exit × Store) (right : Command) : Exit × Store :=
  match left with
  | (.normal prior,s) =>
    let (e,t) := right s
    (e.fill prior,t)
  | abrupt => abrupt

def declare (f : Field) (v : Text) : Command :=
  fun s => (.normal none,put s f (.text v))

def label : Target → Option String
  | .nearest => none
  | .nested => some "do_in"
  | .outer => some "do_out"

structure Inner where
  condition : Scalar
  before : Text
  target : Target
  after : Text
  deriving Lean.ToExpr

def Inner.written (g : Inner) (s : Store) := put s .innerBefore (.text g.before)

def Inner.body (g : Inner) (s : Store) :=
  sequence (declare .innerBefore g.before s)
    (fun u => sequence (.stop (label g.target) none,u) (declare .innerAfter g.after))

def Inner.code (g : Inner) : Code Store :=
  ⟨fun s => (.ok (.primitive g.condition.datum),s),g.body⟩

def Inner.exit (g : Inner) (s : Store) : Final Store :=
  ⟨.body,.stop (label g.target) (some .undef),g.written s⟩

def Inner.out (g : Inner) (o : Order) (s : Store) : Final Store :=
  match o with
  | .pre => if g.condition.test then g.exit s else ⟨.test,.normal (some .undef),s⟩
  | .post => g.exit s

theorem Inner.stops (g : Inner) (s : Store) :
    g.body s = (.stop (label g.target) none,g.written s) ∧ (g.written s).c = s.c :=
  ⟨rfl,rfl⟩

theorem Inner.steps (g : Inner) (o : Order) (s : Store) :
    Execution o g.code ["do_in"] (tests o 0) s (g.out o s) := by
  have post : Execution .post g.code ["do_in"] 0 s (g.exit s) :=
    WhileLoop.post_exit (e := .stop (label g.target) none) (g.stops s).1 rfl
  cases o with
  | post => exact post
  | pre =>
    cases h : g.condition.test with
    | false =>
      rw [Inner.out,h]
      exact WhileLoop.test_false (a := .primitive g.condition.datum) rfl h
    | true =>
      rw [Inner.out,h]
      exact (WhileLoop.shifted (a := .primitive g.condition.datum) (t := s) rfl h).mpr post

def Inner.finish (g : Inner) (o : Order) (s : Store) : Exit × Store :=
  let r := g.out o s
  (discharge (some "do_in") r.exit,r.state)

theorem Inner.effect (g : Inner) (o : Order) (s : Store)
    (entry : o = .pre → g.condition.test = true) :
    g.finish o s =
      ((if g.target = .outer then .stop (some "do_out") (some .undef)
        else .normal (some .undef)),g.written s) := by
  have ran : g.out o s = g.exit s := by
    cases o with
    | pre => rw [Inner.out,entry rfl];rfl
    | post => rfl
  rw [finish,ran]
  cases g with
  | mk a b t c => cases t <;> rfl

end JsProof.Test262.WhileLabel
