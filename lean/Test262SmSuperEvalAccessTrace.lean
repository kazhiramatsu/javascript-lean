import Test262SmSuperEvalAccess

/-!
Prove both the outer Get and Set operations and the three direct eval executions. A mismatch in either the inner program or the harness comparison fails this check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperEval
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open Objects.Iteration
open SmSuperHome (Creates creates putMethod)
open SmSuperDelete (ctor superCall method same endCheck)
open SmSuperDispatch (number)

theorem matchValue {h : Store} {i k recv fuel x t} {ops : Calls Unit}
    (got : Get ops h i k recv fuel (.normal x,t)) (y : V) :
    HarnessSelf.equal x y = true ↔ Get ops h i k recv fuel (.normal y,t) := by
  rw [HarnessSelf.same_iff]
  constructor
  · intro same;cases same;exact got
  · intro other;cases got.deterministic other;rfl

namespace Getter

abbrev ReadB (p : Access) (n : Nat) := Evaluated owner (run none) p.reader .get
  (after n) (num n) (after n)

abbrev SetB (p : Access) := Evaluated owner (run (some (num p.b))) p.writer .set
  (after p.a) .undef (after p.b)

theorem readB {p n} (e : ReadB p n) :
    Get (calls p) (after n) 19 (key "b") recv 2 (.normal (num n),after n) := by
  have call : calls p 16 recv [] (after n) = (.normal (num n),after n) := by
    change (match dynamic owner (run none) p.reader (after n) with
      | some (.normal v,t) => (Completion.normal v,t)
      | _ => (.typeError,after n)) = _
    rw [e.result]
  rw [← call]
  exact ⟨_,.parent (o:=(SmSuperDelete.receiver 12).put prop (.fresh (num n))) rfl rfl rfl
    (.own (o:=home) rfl rfl),.getter⟩

theorem setB {p} (e : SetB p) :
    Set (calls p) (after p.a) 19 (key "b") (num p.b) recv 2 (.normal true,after p.b) := by
  have call : calls p 17 recv [num p.b] (after p.a) = (.normal .undef,after p.b) := by
    change (match dynamic owner (run (some (num p.b))) p.writer (after p.a) with
      | some (.normal _,t) => (Completion.normal Value.undef,t)
      | _ => (.typeError,after p.a)) = _
    rw [e.result]
  have write : Write (calls p) (after p.a) (key "b") (num p.b) recv
      (some (.accessor (some 16) (some 17) false true))
      (Outcome.map (fun _ => true) (calls p 17 recv [num p.b] (after p.a))) := .setter
  rw [call] at write
  exact ⟨_,.parent (o:=(SmSuperDelete.receiver 12).put prop (.fresh (num p.a))) rfl rfl rfl
    (.own (o:=home) rfl rfl),write⟩

structure Trace (p : Access) : Prop where
  built : Built
  directWrite : Set (calls p) before 19 (key "a") (num p.a) recv 2 (.normal true,after p.a)
  direct : Get (calls p) (after p.a) 19 (key "a") recv 2 (.normal (num p.a),after p.a)
  firstRead : ReadB p p.a
  first : Get (calls p) (after p.a) 19 (key "b") recv 2 (.normal (num p.a),after p.a)
  update : SetB p
  write : Set (calls p) (after p.a) 19 (key "b") (num p.b) recv 2 (.normal true,after p.b)
  lastRead : ReadB p p.b
  last : Get (calls p) (after p.b) 19 (key "b") recv 2 (.normal (num p.b),after p.b)
  retained : Get deny (after p.b) 19 prop recv 1 (.normal (num p.b),after p.b)

theorem trace {p : Access} (reader : Parsed p.reader .get) (writer : Parsed p.writer .set) :
    Trace p := by
  have a : ReadB p p.a := evaluated reader rfl rfl
  have b : SetB p := evaluated writer rfl rfl
  have c : ReadB p p.b := evaluated reader rfl rfl
  exact ⟨built,set_iff.mpr rfl,get_iff.mpr rfl,a,readB a,b,setB b,c,readB c,get_iff.mpr rfl⟩

def check (p : Access) :=
  decide (decode p.reader = some .get) && (decide (decode p.writer = some .set) &&
   (HarnessSelf.equal (num p.a) (num p.checkA) && (HarnessSelf.equal (num p.a) (num p.checkB) &&
    HarnessSelf.equal (num p.b) (num p.finalB))))

def Checks (p : Access) :=
  Get (calls p) (after p.a) 19 (key "a") recv 2 (.normal (num p.checkA),after p.a) ∧
  Get (calls p) (after p.a) 19 (key "b") recv 2 (.normal (num p.checkB),after p.a) ∧
  Get (calls p) (after p.b) 19 (key "b") recv 2 (.normal (num p.finalB),after p.b)

theorem check_iff {p} : check p = true ↔ Trace p ∧ Checks p := by
  have iff (t : Trace p) :
      (HarnessSelf.equal (num p.a) (num p.checkA) && (HarnessSelf.equal (num p.a) (num p.checkB) &&
        HarnessSelf.equal (num p.b) (num p.finalB))) = true ↔ Checks p := by
    rw [Checks,Bool.and_eq_true,matchValue t.direct,Bool.and_eq_true,matchValue t.first,matchValue t.last]
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decode_iff,decode_iff]
  constructor
  · rintro ⟨a,b,c⟩
    have t := trace (p:=p) a b
    exact ⟨t,(iff t).mp c⟩
  · rintro ⟨t,ok⟩
    exact ⟨t.firstRead.source,t.update.source,(iff t).mpr ok⟩

end Getter

end JsProof.Test262.SmSuperEval
