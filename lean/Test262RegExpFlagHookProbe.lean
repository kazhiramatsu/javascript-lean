import Test262RegExpFlagHookHooks

/-! The receiver is a real RegExp. Resolve its inherited @@replace,
convert the omitted replacement and call the flags getter before
deciding whether to write zero. A normal miss returns the input. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpFlagHook
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpRecompile (Machine Parsed runtime)
open RegExpTemplate (text)
open StringMatchIterator (builtinExec)
open RegExpLiveCursor (Names Placed place placed result construct Constructed constructed)
open RegExpExecArguments (read saw Saw)
open RegExpMatchReject (put written)
open RegExpRecompile (ports original codes)
open RegExpLiveCursor (cast_text)
open Objects.RegExpMatches (request)
open RegExpReplace (firstMiss missed Missed Prepared)

theorem prepare (x : Hook) (i : ObjectId) (p : Parsed) (r : Objects.RegExpContext.Rule)
    (h : World) : Prepared (library x i p r) h .undef
      (.normal (.template (Assignments.ascii "undefined")),h) := by
  have plain : RegExpReplace.callable (library x i p r) h .undef = false := rfl
  rw [Prepared,plain,ite_eq_right (by decide)]
  exact .normal (Strings.coerce_iff.mp rfl) rfl

def path (name : String) (i : ObjectId) :=
  RegExpBirth.lookup name i :: RegExpProtocol.Kind.replace.path i

def probe (name : String) (x : Hook) (m : Machine) (i : ObjectId) (s : Text) : Option World := do
  let p ← m.slots i
  let .units r := p.matcher | none
  let flags := codes (original p)
  if resolve m.heap (path name i) && Strings.allowed s &&
      ports m i && Strings.allowed flags then
    firstMiss (library x i p r).exec (request i s flags) m.heap
  else none

def Probed (name : String) (x : Hook) (m : Machine) (i : ObjectId) (s : Text) (t : World) :=
  Resolved m.heap (path name i) ∧
  ∃ p r, m.slots i = some p ∧ p.matcher = .units r ∧
    Missed (library x i p r).exec (request i s (codes (original p))) m.heap t ∧
    RegExpSubstitution.Applied (library x i p r) m.heap (.object i) (text s) .undef
      (.normal (text s),t)

theorem probed (ok : probe name x m i s = some t) : Probed name x m i s t := by
  unfold probe at ok
  obtain ⟨p,hit,tail⟩ := Assign.bind_some_iff.mp ok
  split at tail
  next r eq =>
    dsimp only at tail
    split at tail
    next good =>
      obtain ⟨a,codesOk⟩ := Bool.and_eq_true_iff.mp good
      obtain ⟨b,route⟩ := Bool.and_eq_true_iff.mp a
      obtain ⟨seen,subject⟩ := Bool.and_eq_true_iff.mp b
      have done := missed tail
      have read := RegExpRecompile.readsFlags (original p) route
      exact ⟨resolved seen,p,r,hit,eq,done,
        .normal (cast_text (Strings.allowed_iff.mp subject)) (.normal (prepare x i p r m.heap)
          (.normal read (.normal (cast_text (Strings.allowed_iff.mp codesOk))
            (.normal (done.scanned 0) rfl))))⟩
    next => cases tail
  next => cases tail

end JsProof.Test262.RegExpFlagHook
