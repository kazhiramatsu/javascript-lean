import Test262SmTargetLexicalEval
import ObjectHasInstanceWalk

/-!
A missing enclosing function makes new.target an early error in the admitted Script grammar. Classify only a recognized operand. Each fresh SyntaxError reaches the ordinary instanceof path and is also eligible for the constructor check of assert.throws.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetLexical
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)
open SmTargetCall (target same counter loopHead world proto current expected Rounds)
open CallTarget (Frame getNewTarget)

-- The top-level direct caller has no function environment. An arrow
-- contributes no own this. An indirect eval starts at the global scope.
inductive Site where | script | arrow | indirect

def Site.direct : Site → Bool | .indirect => false | _ => true

def Site.outer (f : Frame) : Site → List (Option Frame)
  | .script => []
  | .arrow => [none]
  | .indirect => [some f]

def Site.visible (f : Frame) (site : Site) :=
  if site.direct then site.outer f else []

theorem outside (site : Site) (f : Frame) : getNewTarget (site.visible f) = none := by
  cases site <;> rfl

def invalid : Expr → Bool | .nested .. => false | _ => true

def globalEngine (f : Frame) (site : Site) : EvalResult.Engine Expr World where
  parse text := do
    let e ← decode text
    if (getNewTarget (site.visible f)).isNone && invalid e then pure .syntaxError
    else pure (.body false e)
  eval _ _ _ _ := none

def Rejected (site : Site) (source : Text) (h : World) :=
  ∀ strict f, EvalResult.Performs (globalEngine f site) true ⟨strict,site.direct⟩
    (.primitive (.text source)) h .syntaxError h

theorem rejects {text e} (parsed : Parsed text e) (bad : invalid e = true)
    (site : Site) (h : World) : Rejected site text h := by
  intro strict f
  refine .invalid (text:=text) rfl rfl ?_
  change (do
    let expr ← decode text
    if (getNewTarget (site.visible f)).isNone && invalid expr then pure .syntaxError
    else pure (.body false expr)) = some (EvalResult.Decoded.syntaxError (P:=Expr))
  refine repack (decode_iff.mpr parsed) ?_
  rw [outside,bad];rfl

def parent : HasInstance.Read TryCatch.State := fun h i => do pure (.normal (← h.node i).prototype,h)

def has : HasInstance.Ops TryCatch.State where
  callable _ i := i == 12
  target _ _ := none
  delegate _ _ _ := none
  prototype h i := Objects.get TryCatch.calls h i (key "prototype") (.object i) 1
  walk h v p := HasInstance.follow parent p 1 h v

def Identified (h : World) :=
  let t := next .syntax h
  HasInstance.ResultOf has t (.object 12) (.object h.nodes.length) (.normal true,t)

theorem identify {h} (ok : Ready h) : Identified h := by
  have a := ok.checked .syntax
  have b : (next .syntax h).node 12 = some (HarnessSelf.ctor "SyntaxError" 13) :=
    ok.after .syntax _ _ rfl
  have read : Get TryCatch.calls (next .syntax h) 12 (key "prototype") (.object 12) 1
      (.normal (.object 13),next .syntax h) := ⟨_,.own b rfl,.data⟩
  change ∃ first, _ ∧ HasInstance.Continued has h.nodes.length first (.normal true,next .syntax h)
  refine ⟨_,get_iff.mp read,.walked ?_⟩
  change HasInstance.follow parent 13 1 (next .syntax h) h.nodes.length = _
  have got : parent (next .syntax h) h.nodes.length = some (.normal (some 13),next .syntax h) := by
    unfold parent
    rw [a.added];rfl
  rw [HasInstance.follow,got];rfl

def Failed (site : Site) (required : Expr) (text : Text) (h : World) :=
  Parsed text required ∧ Rejected site text h ∧ Checked .syntax h (next .syntax h) ∧ Identified h

theorem failed_iff {h e source} {site : Site} (ready : Ready h) (bad : invalid e = true) :
    decode source = some e ↔ Failed site e source h := by
  rw [decode_iff]
  exact ⟨fun read => ⟨read,rejects read bad site h,ready.checked _,identify ready⟩,And.left⟩

def compiled : SmStrictSyntax.Shape Unit := fun _ t => do
  let .immediate ← inner t | none
  pure ()

def Compiled (code : Text) :=
  DynamicFunction.Prepared SmStrictSyntax.identity SmStrictSyntax.identity ()
    [code] (.ok ⟨[],code⟩,()) ∧ SmStrictSyntax.Decoded compiled (SmStrictSyntax.block code) ()

def h0 := HarnessSelf.initial
def h1 := next .syntax h0
def h2 := next .syntax h1

def Plan.allowed : Plan → Bool
  | .pause => true
  | .escape ctor code => decide (SmStrictSyntax.analyze compiled (SmStrictSyntax.block ctor) = some ()) &&
      decide (decode code = some .closure)
  | .evaluate a b c => decide (decode a = some .read) &&
      (decide (decode b = some .read) && decide (decode c = some .read))

def Prepared : Plan → Prop
  | .pause => True
  | .escape ctor code => Compiled ctor ∧ Failed .arrow .closure code h0
  | .evaluate a b c => Failed .script .read a h0 ∧ Failed .arrow .read b h1 ∧ Failed .indirect .read c h2

theorem prepared_iff {p} : Plan.allowed p = true ↔ Prepared p := by
  have a := SmIntrinsicError.initial
  have b := a.after .syntax
  have c := b.after .syntax
  cases p with
  | pause => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | escape code input =>
    rw [Plan.allowed,Bool.and_eq_true_iff,decide_eq_true_iff,decide_eq_true_iff,SmStrictSyntax.decoded_iff,
      failed_iff (site:=.arrow) a rfl]
    exact ⟨fun ok => ⟨⟨SmStrictSyntax.prepared _,ok.1⟩,ok.2⟩,fun ok => ⟨ok.1.2,ok.2⟩⟩
  | evaluate =>
    rw [Plan.allowed,Bool.and_eq_true_iff,decide_eq_true_iff,Bool.and_eq_true_iff,decide_eq_true_iff,
      decide_eq_true_iff,failed_iff (site:=.script) a rfl,failed_iff (site:=.arrow) b rfl,
      failed_iff (site:=.indirect) c rfl]
    exact Iff.rfl

end JsProof.Test262.SmTargetLexical
