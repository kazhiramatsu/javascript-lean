import JFlowCertificate
import Test262Reflexivity

/-!
A complete source and contract example. All exports accept every
BigInt, including zero. The quotient has an exceptional postcondition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
namespace JsProof.JSCert.FlowBridge.Programs
open JsProof.Flow JsProof.Test262 Certificate

def src := "export function divide(x) { return 12n / x; }\n" ++
  "export function twice(x) { return ~~x; }\n" ++
  "export function together(x, y) { return (x + y) << 1n; }\n"
def divide : Flow.Decl := ⟨"divide",["x"],true,
  [.ret (.binary .div (.lit (big 12)) (.ident "x"))]⟩
def twice : Flow.Decl := ⟨"twice",["x"],true,
  [.ret (.unary .complement (.unary .complement (.ident "x")))]⟩
def together : Flow.Decl := ⟨"together",["x","y"],true,
  [.ret (.binary .shl (.binary .add (.ident "x") (.ident "y")) (.lit (big 1)))]⟩
def program : Module := [divide,twice,together]

def result (x : Int) : Reply :=
  if x = 0 then .error .rangeError else .ok (big (Int.tdiv 12 x))

def quotient := single "divide" big (fun _ => True) result
def identity := bigint "twice" (fun _ => True) id
def twiceSum : Flow.Contract where
  name := "together"
  pre := fun _ _ args => ∃ x y, args = [big x,big y]
  post := fun initial _ args out final => final = initial ∧
    ∀ x y, args = [big x,big y] → out = .ok (big ((x+y)*2))

def contracts : Contracts := [quotient,identity,twiceSum]

theorem parsed : Flow.parse src = .ok program := by kernel_rfl

def division : ReadFormula.Term := .arithmetic .div (.constant _ (.int 12)) (.arg "x")
def restore : ReadFormula.Term := .prefixOp .bits (.prefixOp .bits (.arg "x"))

theorem divide_ok : Proof 3 program divide quotient := by
  apply forBigInt (fn := divide) (term := division) (witness := 0) trivial rfl
  intro heap receiver x _
  refine ⟨?_,?_⟩
  · intro key member
    change key ∈ ["x"] at member
    cases List.mem_singleton.mp member
    exact ⟨_,.int x,rfl⟩
  · let s := entry divide heap receiver [big x]
    let ctx := locals program s ["x"]
    change ((BinaryScript.Big.run .div 12 x).map
      (fun r => (r.map big,ctx))).map (fun p => Comma.reply p.1) = some (result x)
    rw [BinaryScript.Big.run,result]
    split <;> rfl

theorem twice_ok : Proof 3 program twice identity := by
  apply forBigInt (fn := twice) (term := restore) (witness := 0) trivial rfl
  intro heap receiver x _
  refine ⟨?_,?_⟩
  · intro key member
    change key ∈ ["x"] at member
    cases List.mem_singleton.mp member
    exact ⟨_,.int x,rfl⟩
  · change some (.ok (big (BinaryScript.Big.complement (BinaryScript.Big.complement x))) : Reply)
      = some (.ok (big x))
    rw [BinaryScript.Big.involution]

def shifted : ReadFormula.Term :=
  .arithmetic .shl (.arithmetic .add (.arg "x") (.arg "y")) (.constant _ (.int 1))

theorem together_ok : Proof 3 program together twiceSum := by
  refine ⟨rfl,Contract.witness (args := [big 0,big 0]) ?_ ⟨0,0,rfl⟩,shifted,rfl,?_⟩
  · intro v member
    rcases List.mem_cons.mp member with rfl | last
    · trivial
    · cases List.mem_singleton.mp last
      trivial
  · rintro heap receiver args ⟨x,y,rfl⟩
    refine ⟨?_,.ok (big ((x+y)*2)),rfl,rfl,?_⟩
    · intro key member
      change key ∈ ["x","y"] at member
      rcases List.mem_cons.mp member with rfl | last
      · exact ⟨_,.int x,rfl⟩
      · cases List.mem_singleton.mp last
        exact ⟨_,.int y,rfl⟩
    · intro u v eq
      cases eq
      rfl

theorem certificate : Certificate.File src 3 program contracts :=
  ⟨parsed,(by intro h; cases h),(by decide +kernel),.cons divide_ok (.cons twice_ok (.cons together_ok .nil))⟩

theorem complete : ModuleResult src program contracts := certificate.checked

/-- A specification that hides the zero-divisor exception is inconsistent
even if the implementation of every other function is left untouched. -/
theorem wrong_answer (n : Nat) (normal : Int → Int) :
    ¬ Proof n program divide (bigint "divide" (fun _ => True) normal) := by
  intro falseProof
  let heap := (Module.initial program).heap
  obtain ⟨out,s,run,_,meet⟩ := (satisfies divide_ok []).body heap .undef [big 0] ⟨0,rfl,trivial⟩
  obtain ⟨other,t,bad,_,claim⟩ :=
    (satisfies falseProof []).body heap .undef [big 0] ⟨0,rfl,trivial⟩
  have same := (run.deterministic bad).1
  rw [meet 0 rfl trivial,claim 0 rfl trivial] at same
  cases same

theorem missing_helper (n : Nat) : ¬ Certificate.File src n program [quotient,identity] := by
  intro incomplete
  have same := incomplete.checked.names
  cases same

theorem effects_rejected (n : Nat) (x : String) :
    ReadFormula.translate n (.assign (.ident x) (.lit (big 0))) = none := by
  cases n <;> rfl

end JsProof.JSCert.FlowBridge.Programs
