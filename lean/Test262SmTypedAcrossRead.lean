import Test262SmTypedAcrossView

/-!
The two loops traverse the pinned shell union. Recover each name substitution and require the whole eval source to denote foreign construction using the exported donor. The array length comes from the allocated input object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedAcross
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


open SmTypedClone (Payload Accepted decode)
open SmTypedWrap (Substitution expand reads Read reads_iff)

abbrev lex := TemplateValues.lex

structure Program where
  items : List Nat
  expression : Substitution
  deriving Lean.ToExpr

def Program.input (p : Program) := decode p.items

def loop (x : String) := take [.word "for",.lp,.word "var",.word x,.word "of",
  .word "anyTypedArrayConstructors",.rp,.lc]

def expect := take [.word "assert",.dot,.word "sameValue",.lp,.word "copied",.dot,
  .word "buffer",.dot,.word "byteLength",.comma,.word "arr",.dot,.word "length",
  .star,.word "constructor2",.dot,.word "BYTES_PER_ELEMENT",.rp,.semi]

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "g",.eq,.word "$262",.dot,.word "createRealm",.lp,.rp,
    .dot,.word "global",.semi,.word "var",.word "arr",.eq,.lb] ts
  let (xs,t) ← SmTypedDetach.items 32 t
  let t ← loop "constructor" (← take [.semi] t)
  let t ← take [.word "var",.word "tarr",.eq,.word "new",.word "constructor",.lp,
    .word "arr",.rp,.semi] t
  let t ← loop "constructor2" t
  let t ← take [.word "var",.word "copied",.eq,.word "new",.word "constructor2",.lp,
    .word "tarr",.rp,.semi] t
  let t ← take [.word "g",.dot,.word "tarr",.eq,.word "tarr",.semi,
    .word "copied",.eq] (← expect t)
  let (expression,t) ← expand "constructor2" t
  let [] ← take [.rc,.rc] (← expect t) | none
  pure ⟨xs,expression⟩

def generates (e : Element) (ts : Tokens) :=
  decide (take [.word "new",.word e.name,.lp,.word "tarr",.rp,.semi] ts = some [])

def approved (p : Program) :=
  SmTypedClone.accepts p.input &&
    SmTypedShell.order.all (fun e => fits e p.input.length &&
      reads (p.expression.code e) (generates e))

structure Checked (p : Program) : Prop where
  accepted : Accepted p.input
  entries : ∀ e ∈ SmTypedShell.order, Fits e p.input.length ∧
    Read (p.expression.code e) (generates e)

theorem checked_iff {p} : approved p = true ↔ Checked p := by
  rw [approved,Bool.and_eq_true,SmTypedClone.accepts_iff,Values.checked_all]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    intro e member
    have h := b e member
    rw [Bool.and_eq_true,fits_iff,reads_iff] at h
    exact h
  · intro ok
    refine ⟨ok.accepted,?_⟩
    intro e member
    rw [Bool.and_eq_true,fits_iff,reads_iff]
    exact ok.entries e member

theorem Checked.each {p c} (ok : Checked p) (mem : c ∈ roster .any) :
    Fits c.element p.input.length ∧
      Read (p.expression.code c.element) (generates c.element) :=
  ok.entries c.element (SmTypedClone.numeric mem).1

theorem Checked.length {p} (ok : Checked p) :
    ∃ i h t o, SmSuperSpread.Allocated SmSuperSpread.initial (p.input.map Value.primitive) i h ∧
      SmSuperSpread.Spread h i p.input.length (p.input.map Value.primitive) t ∧
      h.node i = some o ∧ Arrays.lengthOf o = some (p.input.length,true) := by
  obtain ⟨i,h,t,fresh,iterated⟩ := ok.accepted.array
  obtain ⟨o,made,_,node⟩ := fresh.literal
  have size := (Arrays.literal_length made).1
  rw [List.length_map,List.length_map] at size
  rw [List.length_map] at iterated
  exact ⟨i,h,t,o,fresh,iterated,node,size⟩

end JsProof.Test262.SmTypedAcross
