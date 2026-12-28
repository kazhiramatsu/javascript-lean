import Test262RegExpSpaceLoopCheck

/-! Distinct Script var bindings. The four scalars and one dense
array retain their roles across iterations. Only the code-unit
number and string values pass between the separate Array, String
and RegExp projections. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpSpaceLoop
open Objects
open RegExpSweep (Bound Written Read Declared declare declared vacant vacant_bound num)
open RegExpSpace (start)
open TopLevel (Env globalWrite)
open Values (Number)

inductive Role where
  | cursor | spare | subject | result | table
  deriving Lean.ToExpr, DecidableEq

def roles : List Role := [.cursor,.spare,.subject,.result,.table]

structure Names where
  cursor : String
  spare : String
  subject : String
  result : String
  table : String
  deriving Lean.ToExpr

def Names.name (x : Names) : Role → String
  | .cursor => x.cursor
  | .spare => x.spare
  | .subject => x.subject
  | .result => x.result
  | .table => x.table

def Names.key (x : Names) (r : Role) := PrimitiveHome.key (x.name r)

def Names.declarations (x : Names) := roles.map x.key

def Names.check (x : Names) :=
  roles.all fun a => Realm.scriptIdentifier (x.name a) && roles.all
    (fun b => decide (x.key a = x.key b → a = b))

def Names.ready (x : Names) :=
  x.check && match declare x.declarations start with
    | none => false
    | some e => roles.all fun r => vacant e (x.key r)

theorem every {f : Role → Bool} (ok : roles.all f = true) (r : Role) : f r = true := by
  unfold roles at ok
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true_iff,and_true] at ok
  cases r
  · exact ok.1
  · exact ok.2.1
  · exact ok.2.2.1
  · exact ok.2.2.2.1
  · exact ok.2.2.2.2

def Separate (x : Names) :=
  (∀ a, Realm.scriptIdentifier (x.name a) = true) ∧
    ∀ a b, x.key a = x.key b → a = b

theorem separated {x : Names} (ok : x.check = true) : Separate x := by
  refine ⟨fun a => (Bool.and_eq_true_iff.mp (every ok a)).1,fun a b => ?_⟩
  exact of_decide_eq_true (every (Bool.and_eq_true_iff.mp (every ok a)).2 b)

structure Cells (x : Names) (e : Env) : Prop where
  names : Separate x
  writable : ∀ a, ∃ v, Bound e (x.key a) v

theorem Cells.ne (ok : Cells x e) (different : a ≠ b) : x.key a ≠ x.key b :=
  fun same => different (ok.names.2 a b same)

theorem Cells.store (ok : Cells x e) (a : Role) (v : Objects.Value) :
    Written e (x.key a) v (globalWrite e (x.key a) v) ∧
    Bound (globalWrite e (x.key a) v) (x.key a) v ∧
    Cells x (globalWrite e (x.key a) v) := by
  obtain ⟨_,old⟩ := ok.writable a
  obtain ⟨written,new⟩ := old.write v
  refine ⟨written,new,ok.names,fun b => ?_⟩
  by_cases eq : b = a
  · subst b;exact ⟨v,new⟩
  obtain ⟨w,held⟩ := ok.writable b
  exact ⟨w,held.keep (ok.ne eq) v⟩

structure At (x : Names) (i : Nat) (e : Env) : Prop where
  cells : Cells x e
  cursor : Bound e (x.key .cursor) (num i)
  table : Bound e (x.key .table) (.object 3)

def Setup (x : Names) (e : Env) :=
  ∃ a b, Declared x.declarations start a ∧
    (∀ r, Bound a (x.key r) .undef) ∧
    Written a (x.key .table) (.object 3) b ∧
    Written b (x.key .cursor) (num 0) e ∧ At x 0 e

theorem setup {x : Names} (ok : x.ready = true) : ∃ e, Setup x e := by
  obtain ⟨safe,ok⟩ := Bool.and_eq_true_iff.mp ok
  split at ok
  next => cases ok
  next e decl =>
    have unset := fun r => vacant_bound (every ok r)
    have first : Cells x e := ⟨separated safe,fun r => ⟨_,unset r⟩⟩
    obtain ⟨list,held,loaded⟩ := first.store .table (.object 3)
    obtain ⟨zero,cursor,live⟩ := loaded.store .cursor (num 0)
    exact ⟨_,e,_,declared decl,unset,list,zero,live,cursor,
      held.keep (loaded.ne (by decide)) _⟩

theorem At.assign (ok : At x i e) (r : Role) (notCounter : r ≠ .cursor)
    (notArray : r ≠ .table) (v : Objects.Value) :
    Written e (x.key r) v (globalWrite e (x.key r) v) ∧
    Bound (globalWrite e (x.key r) v) (x.key r) v ∧ At x i (globalWrite e (x.key r) v) := by
  obtain ⟨wrote,bound,later⟩ := ok.cells.store r v
  exact ⟨wrote,bound,later,ok.cursor.keep (ok.cells.ne (Ne.symm notCounter)) _,
    ok.table.keep (ok.cells.ne (Ne.symm notArray)) _⟩

structure Incremented (x : Names) (i : Nat) (e t : Env) : Prop where
  read : Read e (x.key .cursor) (num i)
  exact : Strings.Series.Sum i 1
  assigned : Written e (x.key .cursor) (num (i+1)) t
  ready : At x (i+1) t

theorem increment (ok : At x i e) (small : i < 65536) :
    ∃ t, Incremented x i e t := by
  obtain ⟨wrote,cursor,later⟩ := ok.cells.store .cursor (num (i+1))
  exact ⟨_,ok.cursor.read,Strings.Series.addition small,wrote,later,cursor,
    ok.table.keep (ok.cells.ne (by decide)) _⟩

end JsProof.Test262.RegExpSpaceLoop
