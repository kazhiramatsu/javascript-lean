import Test262SmTypedClonePoison
import Test262SmTypedDetachRead

/-!
A poisoned buffer constructor is installed on each donor. The copy route preserves its throwing species property and returns an ordinary fresh ArrayBuffer in all 100 pairs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedClone
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V key str flag num unpack repack guarded ascii)
open TypedArrays (Witness Element)
open TypedArrays.Species (big)
open TypedArrays.Construction (Initialized)
open TypedArrays.Copy (Path geometry target)
open TypedArrays.Transfer (Copied lane)
open TypedCtorCopy (destination readAt Converted)
open TypedArrayIndex (Filled region converted exactCell Snapshot)
open TypedArrayResize (format)
open ByteConversions (atIndex)
open DataViews (Bytes)
open SmTypedShell (Ctor roster Group)
open FunctionNew (Store deny)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open SmSuperSpread (number)


abbrev lex := SmGeneratorSyntax.lex

structure Program where
  items : List Nat
  message : Text
  deriving Lean.ToExpr

def decode (ns : List Nat) := ns.map (fun n => Datum.number (.ofNat n))
def Program.input (p : Program) := decode p.items

def nativeLoop (x : String) := take [.word "for",.lp,.word "let",.word x,.word "of",
  .word "typedArrayConstructors",.rp,.lc]

def bodyError (t : Tokens) : Option (Text × Tokens) := do
  let t ← tight (← take [.lp,.rp,.lc,.word "throw"] t)
  let (m,t) ← textToken (← take [.word "new",.word "Error",.lp] t)
  pure (m,← take [.rp,.semi,.rc] t)

def assertProto (x : String) (buffer : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "Object",.dot,
    .word "getPrototypeOf",.lp,.word x] t
  if buffer then take [.dot,.word "buffer",.rp,.comma,.word "ArrayBuffer",.dot,
    .word "prototype",.rp,.semi] t
  else take [.rp,.comma,.word "ctor",.dot,.word "prototype",.rp,.semi] t

def assertBuffer (x : String) := take [.word "assert",.dot,.word "sameValue",.lp,.word x,
  .dot,.word "buffer",.dot,.word "constructor",.comma,.word "ArrayBuffer",.rp,.semi]

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "let",.word "arr",.eq,.word "new",.word "ctor",.lp,.lb]
    (← nativeLoop "ctor" ts)
  let (xs,t) ← SmTypedDetach.items 32 t
  let t ← take [.rp,.semi,.word "arr",.dot,.word "buffer",.dot,.word "constructor",.eq,.lc,
    .word "get",.lb,.word "Symbol",.dot,.word "species",.rb] t
  let (m,t) ← bodyError t
  let t ← nativeLoop "ctor2" (← take [.rc,.semi] t)
  let t ← take [.word "let",.word "arr2",.eq,.word "new",.word "ctor2",.lp,.word "arr",.rp,.semi] t
  let [] ← take [.rc,.rc] (← assertBuffer "arr2" (← assertProto "arr2" true t)) | none
  pure ⟨xs,m⟩

def approved (p : Program) := accepts p.input

def Raises (p : Program) (h : Store) := SpeciesConstructor.Selected (spec p.message) h 0
  (.throwValue (.object h.nodes.length),(h.allocate (thrown p.message)).2)

structure Iteration (p : Program) (c : Ctor) : Prop where
  source : SmTypedInput.Prepared c.element p.input p.input
  donorRead : TypedCtorCopy.LengthRead c.element p.input.length
  assignment : ∀ call : Calls Unit, set call setup 0 SpeciesConstructor.ctorKey
    (.object 2) (.object 0) 2 = some (.normal true,installed)
  before : Raises p installed
  finished : ∃ t, Batch c.element p.input installed t ∧ Raises p t

def Runs (p : Program) := Accepted p.input ∧ Each .native (Iteration p)

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,accepts_iff]
  refine ⟨fun ok => ⟨ok,each_iff.mpr ?_⟩,And.left⟩
  intro c hit
  obtain ⟨assign,here,hot⟩ := setup_exact
  obtain ⟨t,steps⟩ := batch ok hit here
  exact ⟨ok.prepared (numeric hit).1,TypedCtorCopy.measured _ _,assign,would_throw hot _,
    t,steps,would_throw (batch_hot steps hot) _⟩

theorem pair {p a b} (ok : Runs p) (src : a ∈ roster .native) (dst : b ∈ roster .native) :
    ∃ h t, Once p.input a.element b h t := by
  obtain ⟨_,steps,_⟩ := (each_iff.mp ok.2 a src).finished
  exact steps.destination.each dst

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmTypedClone
