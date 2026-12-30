import Test262RegExpTestCursor
import ObjectRegExpGreedyChunk

/-! The fast path certifies the search separately. It still invokes
the existing Set, strict commit and allocation code on the original
subject and returns the actual resulting heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpTestTrailing
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpMatch (Lookup)
open RegExpLiveCursor (place Placed placed safe)
open RegExpModifier (createRx Entered entered)
open RegExpContext (Literal invoke Invoked invoked)
open RegExpExecArguments (read Saw saw)
open RegExpExec (lastKey)
open RegExpGreedyTail (Chunk rule)
open RegExpSteps (ops)
open RegExpMatchReject (put written)
open RegExpCursor (Method)
open RegExpContext (inspectExec checked_exec)
open RegExpCore (AnswerId commit commit_iff)
open Objects.RegExpContext (Rule)

def zero : Objects.Value := .primitive (.number (.ofNat 0))

def atZero (h : World) (i : ObjectId) :=
  match StringMutation.read h i lastKey with
  | some (d,_) => decide (d = zero)
  | none => false

theorem seen (ok : atZero h i = true) : Get ops.getter h i lastKey (.object i)
    ops.fuel (.normal zero,h) := by
  unfold atZero at ok
  split at ok
  next d t hit =>
    have frame := RegExpExecReuse.preserved hit
    have value := of_decide_eq_true ok
    subst d t
    exact StringMutation.read_iff.mp hit
  next => cases ok

theorem asText {x : Chunk} (h : World) (ok : x.complete = true) :
    Strings.Coerced ops.strings h (.primitive (.text x.text)) .string
      ops.strings.codec.asText (.normal x.text,h) := by
  apply Strings.coerce_iff.mp
  change ((if Strings.allowed x.text then some (Objects.Completion.normal x.text) else none).map
    fun c => (c,h)) = _
  rw [ite_eq_left (Chunk.valid ok).2]
  rfl

def fast (lit : Literal) (i : ObjectId) (x : Chunk) (h : World) :
    Option (Outcome State AnswerId) := do
  let .seq (.basic (.one p)) _ := lit.rule.body | none
  if lit.rule = rule p lit.rule.global lit.rule.sticky ∧ x.complete = true ∧ x.ready p = true ∧
      (Method.test.lookup i).check h = true ∧ inspectExec i h .test = true ∧ atZero h i = true
  then commit ops lit.rule.header x.text i (some x.answer) h
  else none

theorem tested (ok : fast lit i x h = some out) :
    Invoked lit.rule i .test (.text x.text) h out ∧
      lit.rule.Selected x.text (.ofNat 0) (some x.answer) := by
  unfold fast at ok
  split at ok
  next p _ _ =>
    split at ok
    next ready =>
      obtain ⟨same,bounds,accept,method,exec,initial⟩ := ready
      have result := Chunk.match_found lit.rule.global lit.rule.sticky accept
      have enough := Chunk.supported lit.rule.global lit.rule.sticky p bounds
      rw [← same] at result enough
      have size : lit.rule.header.captures < Arrays.maxLength := by
        rw [same]
        exact (show 0 < Arrays.maxLength from by decide)
      exact ⟨⟨Lookup.read method,x.text,h,asText h bounds,checked_exec exec,
        enough,.normal (seen initial)
          (.normal (Strings.coerce_iff.mp (show Strings.toNumber ops.strings h zero =
            some (.normal (.ofNat 0),h) from rfl)) ⟨_,result,(commit_iff size).mp ok⟩)⟩,result⟩
    next => cases ok
  next => cases ok

end JsProof.Test262.RegExpTestTrailing
