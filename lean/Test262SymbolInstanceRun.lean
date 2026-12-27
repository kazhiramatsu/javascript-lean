import Test262PrimitiveDispatch
import Test262SymbolAutoBox
import Test262PrimitiveConstructGate

/-! ECMA-262 (2025) §§20.1.2.12, 20.4.3.1, 20.4.4. A Symbol
instance inherits a constructor property from its prototype. This does
not install either internal method on a symbol wrapper. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SymbolInstance
open Objects SymbolPrototype
open PrimitiveHome (address key)
open PrimitiveDispatch (Mode)
open Values (Text)

inductive Global where
  | symbol | object | bigInt
  deriving Repr, Lean.ToExpr

def Global.name : Global → String
  | .symbol => "Symbol"
  | .object => "Object"
  | .bigInt => "BigInt"

def Global.id : Global → ObjectId
  | .symbol => address .current .symbol
  | .object => address .current .object
  | .bigInt => address .current .big

theorem global_read (call : Calls Slots) (i : SymbolId) (g : Global) :
    Get call (withBox i) (address .current .global) (key g.name)
      (.object (address .current .global)) 1 (.normal (.object g.id),withBox i) := by
  have root : (withBox i).node (address .current .global) =
      some (PrimitiveHome.contents .current .global) := rfl
  exact ⟨_,.own (d := .data (.object g.id) true false true) root (by cases g <;> rfl),.data⟩

theorem constructor_read (call : Calls Slots) (i : SymbolId) :
    Get call (withBox i) protoId (key "constructor") (.object protoId) 1
      (.normal (.object Global.symbol.id),withBox i) :=
  ⟨_,.own (o:=prototype) (d:=PrimitiveHome.link .current .symbol) rfl rfl,.data⟩

def receiver (boxed : Bool) (i : SymbolId) : Objects.Value :=
  if boxed then .object wrapperId else .symbol i

theorem lineage_agrees (boxed : Bool) (i : SymbolId) :
    Lineage.objectGet realm (if boxed then withBox i else initial) (receiver boxed i) =
      some (.normal (.object protoId),withBox i) := by
  cases boxed
  · exact lineage i
  · rfl

theorem reflect_differs (i : SymbolId) :
    Lineage.reflectGet initial (.symbol i) = some (.typeError,initial) ∧
    Lineage.reflectGet (withBox i) (.object wrapperId) = some (.normal (.object protoId),withBox i) :=
  ⟨rfl,rfl⟩

structure View where
  boxed : Bool
  description : Option Text
  expected : Global
  deriving Repr, Lean.ToExpr

def View.check (v : View) :=
  Properties.same (.object Global.symbol.id) (.object v.expected.id)

structure Resolved (v : View) (i : SymbolId) : Prop where
  boxing : Boxing.Executes realm initial .call (.symbol i)
    ⟨.normal wrapperId,withBox i,[.box (.symbol i) (.normal wrapperId)]⟩
  lineage : Lineage.objectGet realm (if v.boxed then withBox i else initial) (receiver v.boxed i) =
    some (.normal (.object protoId),withBox i)
  expected : ∀ call : Calls Slots,
    Get call (withBox i) (address .current .global) (key v.expected.name)
      (.object (address .current .global)) 1 (.normal (.object v.expected.id),withBox i)
  actual : ∀ call : Calls Slots,
    Get call (withBox i) protoId (key "constructor") (.object protoId) 1
      (.normal (.object v.expected.id),withBox i)

theorem resolved (i : SymbolId) (ok : View.check v = true) : Resolved v i := by
  have same := Objects.Value.object.inj ((Properties.same_iff ..).mp ok)
  refine ⟨symbol_box i,lineage_agrees v.boxed i,fun c => global_read c i _,?_⟩
  intro call
  rw [← same]
  exact constructor_read call i

structure Allocated (prior : Symbols.Pool) (hist : Symbols.Journal) (d : Option Text)
    (i : SymbolId) : Prop where
  fresh : ∀ x j, Symbols.find x (Symbols.replay prior hist) = some j → j ≠ i
  existsId : Symbols.find (.localId hist.length d)
    (Symbols.replay prior (.create d :: hist)) = some i

theorem allocated (earlier : Symbols.Earlier prior) (hist : Symbols.Journal) (d : Option Text) :
    Allocated prior hist d (Symbols.next (Symbols.replay prior hist)) := by
  have ok := Symbols.creates_fresh earlier hist d
  exact ⟨ok.2,ok.1⟩

inductive Views (prior : Symbols.Pool) : Symbols.Journal → List View → Prop where
  | nil : Views prior hist []
  | next : Allocated prior hist v.description i → Resolved v i →
      Views prior (.create v.description :: hist) vs → Views prior hist (v :: vs)

theorem views (earlier : Symbols.Earlier prior) (ok : vs.all View.check = true) :
    Views prior hist vs := by
  induction vs generalizing hist with
  | nil => exact .nil
  | cons v vs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .next (allocated earlier _ _) (resolved _ ok.1) (ih ok.2)

inductive Error where
  | typeError | rangeError | referenceError
  deriving Repr, Lean.ToExpr, DecidableEq

structure Attempt where
  boxed : Bool
  mode : Mode
  expected : Error
  deriving Repr, Lean.ToExpr

def Attempt.check (a : Attempt) := decide (a.expected = .typeError)

def Attempt.Denied (i j : SymbolId) (a : Attempt) : Prop :=
  a.expected = .typeError ∧ ∀ c : IntrinsicVerify.Capabilities,
    let after := PrimitiveDispatch.fresh c wrapperId
    let v := receiver a.boxed i
    PrimitiveDispatch.capable after a.mode v = false ∧
    ∀ invoke : PrimitiveDispatch.Invoke Slots,
      PrimitiveDispatch.dispatch after invoke a.mode v (.normal [],withBox j) =
        (.typeError,withBox j)

theorem denied (i j : SymbolId) (a : Attempt) (ok : a.check = true) : a.Denied i j := by
  refine ⟨of_decide_eq_true ok,?_⟩
  intro c
  have no : PrimitiveDispatch.capable (PrimitiveDispatch.fresh c wrapperId) a.mode
      (receiver a.boxed i) = false := by
    cases a.boxed
    · rfl
    · exact PrimitiveDispatch.wrapper _ _ _
  exact ⟨no,fun _ => PrimitiveDispatch.rejected _ _ _ _ _ _ no⟩

structure Pair where
  plain : Option Text
  wrapped : Option Text
  attempts : List Attempt
  deriving Repr, Lean.ToExpr

structure Both (prior : Symbols.Pool) (p : Pair) (i j : SymbolId) : Prop where
  left : Allocated prior [] p.plain i
  right : Allocated prior [.create p.plain] p.wrapped j
  retained : Symbols.find (.localId 0 p.plain)
    (Symbols.replay prior [.create p.wrapped,.create p.plain]) = some i
  distinct : i ≠ j
  freshObject : initial.node wrapperId = none
  slot : SymbolPrototype.slot (withBox j) wrapperId = some j
  boxing : Boxing.Executes realm initial .call (.symbol j)
    ⟨.normal wrapperId,withBox j,[.box (.symbol j) (.normal wrapperId)]⟩
  constructor : PrimitiveConstruct.HasConstruct (.intrinsic .symbol)
  calls : BigIntMethod.Visits (Attempt.Denied i j) p.attempts

theorem both (earlier : Symbols.Earlier prior) (ok : p.attempts.all Attempt.check = true) :
    ∃ i j, Both prior p i j := by
  have left := allocated earlier [] p.plain
  have right := allocated earlier [.create p.plain] p.wrapped
  exact ⟨_,_,left,right,Symbols.stable (.localId 1 p.wrapped) left.existsId,
    right.fresh _ _ left.existsId,rfl,(slots _).1,symbol_box _,.symbol,
    BigIntMethod.all (denied _ _) ok⟩

inductive Program where
  | lineage (xs : List View)
  | pair (p : Pair)
  deriving Repr, Lean.ToExpr

def check : Program → Bool
  | .lineage xs => !xs.isEmpty && xs.all View.check
  | .pair p => !p.attempts.isEmpty && p.attempts.all Attempt.check

def Verified : Program → Prop
  | .lineage xs => xs.isEmpty = false ∧ ∀ prior, Symbols.Earlier prior → Views prior [] xs
  | .pair p => p.attempts.isEmpty = false ∧ ∀ prior, Symbols.Earlier prior → ∃ i j, Both prior p i j

theorem verified (ok : check p = true) : Verified p := by
  cases p <;> rw [check,Bool.and_eq_true,Bool.not_eq_true'] at ok
  · exact ⟨ok.1,fun _ earlier => views earlier ok.2⟩
  · exact ⟨ok.1,fun _ earlier => both earlier ok.2⟩

end JsProof.Test262.SymbolInstance
