import Test262RegExpIndexViewRealm

/-! A fresh non-stateful literal reads its own positive-zero
lastIndex. Execute the ordinary matcher before consulting the d bit.
Retain the selected attempt for the parallel index records. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpIndexView
open Objects
open RegExpSteps (ops)
open RegExpCore (Hit)
open RegExpTerminal (Layout Derived)
open RegExpCursor (Called Method)
open StringScripts (World)

def result (x : Input) (a : Hit) :=
  (start x).allocate (RegExpCore.array ops.arrayPrototype x.subject x.captures a)

def eligible (x : Input) :=
  Strings.allowed x.subject && RegExpCore.supported x.code x.subject && RegExpTerminal.accepted x.code

structure Invoked (x : Input) (a : Hit) : Prop where
  fresh : initial.node (entry x).id = none
  initialized : (start x).node (entry x).id = some StringFlags.literal
  method : (Method.exec.lookup (entry x).id).Read (start x)
  shape : Layout x.code
  selected : x.code.Selected x.subject .posZero (some a)
  spans : Derived x.code x.subject a
  called : Called (entry x) .exec (start x) (.primitive (.text x.subject))
    (.normal (.object (result x a).1),(result x a).2)
  issued : (start x).node (result x a).1 = none
  array : (result x a).2.node (result x a).1 =
    some (RegExpCore.array ops.arrayPrototype x.subject x.captures a)

theorem invoked {x : Input} (ok : eligible x = true) (hit : x.code.seek x.subject .posZero = some a) :
    Invoked x a := by
  obtain ⟨yes,shape⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨size,allowed⟩ := Bool.and_eq_true_iff.mp yes
  have small := (of_decide_eq_true (Bool.and_eq_true_iff.mp allowed).1).2
  have layout := RegExpTerminal.layout shape
  have selected := RegExpCore.seek_iff.mp hit
  obtain ⟨_,_,_,fresh,ready,method⟩ := installed x
  refine ⟨fresh,ready,method,layout,selected,RegExpTerminal.derived layout selected,?_,
    (start x).allocate_fresh _,(start x).node_allocate _⟩
  have arg := Strings.coerce_iff.mp (Strings.MatchCreation.primitive size ops.strings (start x))
  have last : Get ops.getter (start x) (entry x).id RegExpExec.lastKey (.object (entry x).id)
      ops.fuel (.normal RegExpConstructor.zero,start x) :=
    ⟨_,.own ready (d := .data RegExpConstructor.zero true false false) rfl,.data⟩
  have converted := Strings.coerce_iff.mp (show Strings.toNumber ops.strings (start x)
      RegExpConstructor.zero = some (.normal .posZero,start x) from rfl)
  have done : RegExpCore.Committed ops x.code x.subject (entry x).id (some a) (start x)
      (.normal (some (result x a).1),(result x a).2) :=
    (RegExpCore.commit_iff small).mp rfl
  exact .normal (a := some (result x a).1) (t := (result x a).2)
    (.normal arg ⟨allowed,.normal last (.normal converted ⟨_,selected,done⟩)⟩) rfl

end JsProof.Test262.RegExpIndexView
