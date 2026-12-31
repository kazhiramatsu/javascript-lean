import Test262SmTypedEmptyRaw

/-!
Two independent backing identities in each typed-array iteration. Fixed live controls distinguish byte length zero from detachment. The size restrictions bound only the supported source fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedEmpty
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrayStates (Layout callbackId)
open TypedArrays (Element)
open SmTypedLoop (Visits)
open Objects.Iteration
open TryCatch (World)

open SmTypedShell (Ctor Group roster)


abbrev lex := SmGeneratorSyntax.lex
structure Program where
  count : Count
  bytes : Count
  deriving Lean.ToExpr

def given (ts : Tokens) : Option (Count × Tokens) := do
  if let some t := take [.rp] ts then return (none,t)
  let (k,t) ← number ts
  pure (some k,← take [.rp] t)

def transfer (x : String) (viaView : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.semi,.word "$DETACHBUFFER",.lp,.word x] t
  let t ← if viaView then take [.dot,.word "buffer"] t else some t
  let t ← take [.rp,.semi] t
  take [.word "new",.word "constructor",.lp,.word x,.rp,.rp,.semi] (← throws "TypeError" t)

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "for",.lp,.word "var",.word "constructor",.word "of",
    .word "typedArrayConstructors",.rp,.lc] ts
  let (n,t) ← given (← take [.word "var",.word "buf",.eq,.word "new",.word "constructor",.lp] t)
  let t ← transfer "buf" true t
  let (b,t) ← given (← take [.word "var",.word "buffer",.eq,.word "new",.word "ArrayBuffer",.lp] t)
  let [] ← take [.rc] (← transfer "buffer" false t) | none
  pure ⟨n,b⟩

def approved (p : Program) := decide (size p.count ≤ 4096 ∧ size p.bytes ≤ 65536)

def exactly (p : Program) (c : Ctor) := Donor c.element p.count ∧ Other c.element p.count p.bytes

def Runs (p : Program) := (size p.count ≤ 4096 ∧ size p.bytes ≤ 65536) ∧
  SmTypedShell.Complete .native (exactly p) 2

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,decide_eq_true_eq]
  exact ⟨fun h => ⟨h,SmTypedShell.complete_iff.mpr fun _ _ =>
    ⟨donor h.1 _,other _ _ h.2⟩⟩,And.left⟩

theorem twenty {p} (run : Runs p) :
    ∃ t : World, SmTypedShell.Loop .native (SmTypedShell.Visit (exactly p) 2) HarnessSelf.initial t ∧
    t.nodes.length = HarnessSelf.initial.nodes.length + 20 ∧
    ∀ i o, HarnessSelf.initial.node i = some o → t.node i = some o := by
  obtain ⟨_,t,loop⟩ := run.2
  have size := SmTypedShell.count loop
  rw [SmTypedShell.sizes.1] at size
  refine ⟨t,loop,size,?_⟩
  have steps := SmTypedShell.loop_iff.mp loop
  clear loop size
  generalize roster .native = xs at steps
  generalize HarnessSelf.initial = h at steps ⊢
  induction steps with
  | done => exact fun _ _ x => x
  | more first _ rest => exact fun _ _ old => rest _ _ (first.2.2.post.2 _ _ old)

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay {source : String} (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmTypedEmpty
