import FlowInput

open JsProof.Flow
namespace UserProof
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

abbrev m := FlowInput.program

def signResult (n : Int) : Reply :=
  if n < 0 then .error .rangeError else .ok (big ((-1 : Int)^n.toNat))

def sign := single "power" big (fun _ => True) signResult
def square := bigint "squared" (fun x => Power.Fits x 2) (fun x => x*x)
def contracts : Contracts := [sign,square]

def first : Decl := ⟨"power",["n"],true,
  [.ret (.binary .exp (.unary .neg (.lit (big 1))) (.ident "n"))]⟩
def second : Decl := ⟨"squared",["x"],true,[.ret (.modify .exp (.ident "x") (.lit (big 2)))]⟩

/-- Covers all BigInt exponents, including RangeError and unbounded parity. -/
theorem first_ok : Satisfies m contracts first sign := by
  refine ⟨rfl,single_live (x := (0 : Int)) trivial trivial,?_⟩
  apply single_body (fun _ _ eq => by cases eq; rfl)
  intro h r n _
  let s : World := ⟨h,[Env.params ["n"] [big n]],r⟩
  have left : Runs (guarded m contracts) (eval m (.unary .neg (.lit (big 1)))) s
      (.ok (big (-1))) s := .done
  have right : Runs (guarded m contracts) (eval m (.ident "n")) s
      (.ok (big n)) s := Runs.localValue rfl
  by_cases negative : n < 0
  · exact ⟨_,s,Runs.returnedError (.inr (.inl rfl))
      (Runs.eager left .exp right (Power.negative _ negative)),rfl,by rw [signResult,ite_eq_left negative]⟩
  · exact ⟨_,s,Runs.returned
      (Runs.binary left rfl right (Power.exact_big (Int.not_lt.mp negative)
        (.inr (.inr (.inl rfl))))),rfl,by rw [signResult,ite_eq_right negative]⟩

/-- The assignment changes the local binding and leaves the incoming heap intact. -/
theorem second_ok : Satisfies m contracts second square := by
  refine ⟨rfl,bigint_live (z := 0) (.inl rfl),?_⟩
  apply bigint_body
  intro h r x ok
  let s : World := ⟨h,[Env.params ["x"] [big x]],r⟩
  let final : World := ⟨h,[Env.params ["x"] [big (x*x)]],r⟩
  have same : primitiveBinary .exp (big x) (big 2) = some (.ok (big (x*x))) := by
    rw [Power.exact_big (by decide) ok]
    rw [show x ^ (2 : Int).toNat = x*x from by
      change x ^ (1 : Nat).succ = x*x
      rw [Int.pow_succ,Int.pow_one]]
  refine ⟨_,final,Runs.returned ?_,rfl,rfl⟩
  exact Runs.modify (raw := .localVar "x") (ref := .localVar "x")
    (a := s) (u := s) (z := s) (w := s) (x := big x) (y := big 2)
    .done .done (.read .done) rfl .done same (.read (.write .done))

theorem checked : Verified m contracts :=
  ⟨(by intro bad; cases bad),(by decide +kernel),.cons first_ok (.cons second_ok .nil)⟩

end UserProof
