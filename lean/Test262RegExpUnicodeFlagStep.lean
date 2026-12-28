import Test262RegExpUnicodeFlagSet

/-! The single binding may be rebound to a new literal between
observations. Property writes and calls keep the original matcher
registry. Changes to the public flag are observable through the heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpUnicodeFlag
open Objects
open Values (Text)
open RegExpClosures (Frame Applied applied)
open RegExpFlags (Flag)

inductive Statement where
  | literal (p : RegExpSyntax.Literal)
  | define (f : Flag) (d : Initial)
  | assign (f : Flag) (a : Input)
  | observe (m : Method) (input : Text) (e : RegExpProtocol.Expected)
  deriving Lean.ToExpr

def request (name : String) (s : Text) : RegExpClosures.Request :=
  ⟨name,false,.datum (.text s)⟩

def step (name : String) (x : Frame) : Statement → Option Frame
  | .literal p => bind x name p
  | .define f d => define x name f d
  | .assign f a => assign x name f a
  | .observe m s e => RegExpClosures.apply m.kind (invoke m) x (request name s) (.result e)

inductive Step (name : String) (x : Frame) : Statement → Frame → Prop where
  | literal : Bound x name p y → Step name x (.literal p) y
  | define : Defined x name f d y → Step name x (.define f d) y
  | assign : Assigned x name f a y → Step name x (.assign f a) y
  | observe : Applied m.kind (Called m) x (request name s) (.result e) y →
      Step name x (.observe m s e) y

theorem stepped (ok : step name x cmd = some y) : Step name x cmd y := by
  cases cmd with
  | literal => exact .literal (bound ok)
  | define => exact .define (defined ok)
  | assign => exact .assign (assigned ok)
  | observe m => exact .observe (applied (sound m) ok)

def overwrites : Statement → Bool
  | .literal _ => true
  | _ => false

theorem preserved (done : Step name x cmd y) (same : overwrites cmd = false) :
    y.literals = x.literals := by
  cases done with
  | literal => cases same
  | define hit =>
    obtain ⟨_,_,_,_,_,_,_,_,eq⟩ := hit
    have keep := congrArg Frame.literals eq
    exact keep
  | assign hit =>
    obtain ⟨_,_,_,_,_,_,eq⟩ := hit
    have keep := congrArg Frame.literals eq
    exact keep
  | observe hit =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,eq⟩ := hit
    have keep := congrArg Frame.literals eq
    exact keep

theorem original_after (done : Step name x cmd y) (same : overwrites cmd = false)
    (slot : x.pattern i = some p) (s : Text) :
    (library y i).exec.builtin y.heap i s =
      if full p then RegExpUnicode.run .ecma2025 (RegExpClosures.core y) p.code y.heap i s
      else RegExpCore.run (RegExpClosures.core y) p.code y.heap i s := by
  refine original ?_ s y.heap
  rw [Frame.pattern,preserved done same];exact slot

end JsProof.Test262.RegExpUnicodeFlag
