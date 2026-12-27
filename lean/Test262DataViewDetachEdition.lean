import Test262DataViewDetach

/-! An edition diagnostic for a numeric DataView accessor read after
a successful host disconnect. There is no resize or allocation schedule
in this case. These scripts must never be counted as passing tests. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.DataViewDetachEdition
open Objects DataViews TypedArrayBrands
open DataViewRange (State)

abbrev lexAll := DataViewScan.lexAll

structure Program where
  buffer : String
  view : String
  initial : Nat
  offset : Nat
  count : Option Nat
  getter : Getter
  expected : Nat
  deriving Repr, Lean.ToExpr

structure Finding where
  getter : Getter
  initial : Nat
  offset : Nat
  count : Nat
  deriving Repr, Lean.ToExpr, DecidableEq

namespace Parser

def setup : Reader (String × String × Nat × Nat × Option Nat)
  | .word keyword :: .word buffer :: .gt :: .word "new" :: .word "ArrayBuffer" ::
    .lp :: rest => do
    guard (keyword = "var" ∨ keyword = "let")
    let (size,.semi :: .word kind :: .word view :: .gt :: .word "new" :: .word "DataView" ::
      .lp :: .word base :: xs) ← TypedArrayBrands.Parser.size rest | none
    guard (kind = keyword ∧ base = buffer ∧ buffer ≠ view)
    guard (DataViewRange.Parser.localId buffer && DataViewRange.Parser.localId view)
    let ((offset,count),.semi :: xs) ← DataViewRange.Parser.extent xs | none
    return ((buffer,view,size,offset,count),xs)
  | _ => none

def program (ts : Tokens) : Option Program := do
  let ((buffer,view,n,off,len),.word "$DETACHBUFFER" :: .lp :: .word name :: .rp :: .semi ::
    .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word target ::
    .dot :: .word key :: .comma :: .decimal expected :: tail) ← setup ts | none
  guard (name = buffer ∧ target = view)
  let getter ← DataViewTable.accessor (.named key)
  let [] ← AccessorScripts.Parser.endAssertion tail | none
  return ⟨buffer,view,n,off,len,getter,expected⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.program (ts.map Lex.Token.kind)

def finding (p : Program) : Finding :=
  ⟨p.getter,p.initial,p.offset,p.count.getD (p.initial-p.offset)⟩

def slotsFor (s : State) := DataViewTable.slots s.heap

def diagnose (p : Program) : Option Finding := do
  guard (p.expected = 0 ∧ p.getter ≠ .buffer)
  let h ← DataViewRange.State.bind {} p.buffer (.buffer p.initial) true
  let t ← h.bind p.view (.view (.named p.buffer) p.offset p.count) true
  let id ← t.target p.buffer
  let u ← t.detach id
  let obj ← u.target p.view
  let v ← slotsFor u obj
  guard (v.buffer = id ∧ v.offset = p.offset ∧ v.fixed = some (finding p).count)
  guard (t.observe id = .live p.initial)
  return finding p

structure Diverges (p : Program) (d : Finding) (h t u : State) (id obj : ObjectId) : Prop where
  buffer : DataViewRange.State.bind {} p.buffer (.buffer p.initial) true = some h
  view : h.bind p.view (.view (.named p.buffer) p.offset p.count) true = some t
  source : t.target p.buffer = some id
  before : t.observe id = .live d.initial
  detached : DataViewDetach.Detached t u (.localId p.buffer) id
  receiver : u.target p.view = some obj
  slot : slotsFor u obj = some ⟨id,d.offset,some d.count⟩
  key : p.getter = d.getter
  expected : p.expected = 0
  failure : DataViews.get (slotsFor u) u.observe (.object obj) d.getter = .error .bounds
  prevents : DataViews.get (slotsFor u) u.observe (.object obj) d.getter ≠ .ok (number 0)
  typeError : Failure.bounds.error = .typeError

private theorem read_failed {u : State} {id obj : ObjectId} {start len : Nat}
    {getter : Getter} (slot : slotsFor u obj = some ⟨id,start,some len⟩)
    (gone : u.observe id = .detached) (numeric : getter ≠ .buffer) :
    DataViews.get (slotsFor u) u.observe (.object obj) getter = .error .bounds := by
  have hit : DataViews.read (slotsFor u) (.object obj) = some (obj,⟨id,start,some len⟩) := by
    rw [DataViews.read,slot];rfl
  have bad := getter_detached hit gone
  cases getter with
  | buffer => exact False.elim (numeric rfl)
  | byteLength => exact bad.2.1
  | byteOffset => exact bad.2.2

theorem sound {p : Program} (ok : diagnose p = some d) :
    ∃ h t u id obj, Diverges p d h t u id obj := by
  rw [diagnose] at ok
  obtain ⟨_,guarded,rest⟩ := Assign.bind_some_iff.mp ok
  have numeric : p.expected = 0 ∧ p.getter ≠ .buffer := by
    by_cases answer : p.expected = 0 ∧ p.getter ≠ .buffer
    · exact answer
    · rw [guard,ite_eq_right answer] at guarded;cases guarded
  obtain ⟨h,buffer,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨t,view,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨id,source,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,removed,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨obj,receiver,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v,hit,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,layout,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,size,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  have same : v.buffer = id ∧ v.offset = p.offset ∧ v.fixed = some (finding p).count := by
    by_cases yes : v.buffer = id ∧ v.offset = p.offset ∧ v.fixed = some (finding p).count
    · exact yes
    · rw [guard,ite_eq_right yes] at layout;cases layout
  have live : t.observe id = .live p.initial := by
    by_cases yes : t.observe id = .live p.initial
    · exact yes
    · rw [guard,ite_eq_right yes] at size;cases size
  have eq : v = ⟨id,p.offset,some (finding p).count⟩ := by
    rw [← same.1,← same.2.1,← same.2.2]
  rw [eq] at hit
  have detached := DataViewDetach.successful (ref := .localId p.buffer) source removed
  have bad := read_failed hit detached.detached numeric.2
  refine ⟨h,t,u,id,obj,buffer,view,source,live,detached,receiver,hit,rfl,numeric.1,bad,?_,rfl⟩
  change DataViews.get (slotsFor u) u.observe (.object obj) p.getter ≠ _
  rw [bad];intro impossible;cases impossible

def Mismatch (d : Finding) (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ ∃ h t u id obj, Diverges p d h t u id obj

theorem mismatch_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (found : diagnose program = some d) (strict : Bool) : Mismatch d strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,sound found⟩

end JsProof.Test262.DataViewDetachEdition
