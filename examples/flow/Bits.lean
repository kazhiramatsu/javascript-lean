import FlowInput

open JsProof.Flow
namespace UserProof
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

abbrev m := FlowInput.program

def restore := bigint "twice" (fun _ => True) id
def divide := bigint "half" (fun _ => True) (fun x => x / 2)
def reject := single "unsigned" big (fun _ => True) (fun _ => .error .typeError)
def contracts : Contracts := [restore,divide,reject]

def first : Decl := ⟨"twice",["x"],true,
  [.ret (.unary .complement (.unary .complement (.ident "x")))]⟩
def second : Decl := ⟨"half",["x"],true,
  [.ret (.modify .shr (.ident "x") (.lit (big 1)))]⟩
def third : Decl := ⟨"unsigned",["x"],true,
  [.ret (.binary .ushr (.ident "x") (.lit (big 0)))]⟩

/-- Complementing twice restores all digits including the infinite sign extension. -/
theorem restored : Satisfies m contracts first restore := by
  refine ⟨rfl,bigint_live (z := 0) trivial,?_⟩
  apply bigint_body
  intro h r x _
  let s : World := ⟨h,[Env.params ["x"] [big x]],r⟩
  have read : Runs (guarded m contracts) (eval m (.ident "x")) s (.ok (big x)) s :=
    Runs.localValue rfl
  have outer := (Bitwise.complement (JsProof.Test262.BinaryScript.Big.complement x)).1
  rw [(Bitwise.complement x).2.2] at outer
  exact ⟨_,s,Runs.returned ((read.unary (Bitwise.complement x).1).unary outer),rfl,rfl⟩

/-- Right shift rounds toward negative infinity. Only the parameter binding changes. -/
theorem halved : Satisfies m contracts second divide := by
  refine ⟨rfl,bigint_live (z := 0) trivial,?_⟩
  apply bigint_body
  intro h r x _
  let s : World := ⟨h,[Env.params ["x"] [big x]],r⟩
  let final : World := ⟨h,[Env.params ["x"] [big (x / 2)]],r⟩
  have same : primitiveBinary .shr (big x) (big 1) = some (.ok (big (x / 2))) := by
    rw [Bitwise.inverse_shift,Bitwise.shift x (by decide)]
    rfl
  refine ⟨_,final,Runs.returned ?_,rfl,rfl⟩
  exact Runs.modify (raw := .localVar "x") (ref := .localVar "x")
    (a := s) (u := s) (z := s) (w := s) (x := big x) (y := big 1)
    .done .done (.read .done) rfl .done same (.read (.write .done))

/-- An unsigned BigInt shift throws even for a zero count. -/
theorem rejected : Satisfies m contracts third reject := by
  refine ⟨rfl,single_live (x := (0 : Int)) trivial trivial,?_⟩
  apply single_body (fun _ _ eq => by cases eq; rfl)
  intro h r x _
  let s : World := ⟨h,[Env.params ["x"] [big x]],r⟩
  have read : Runs (guarded m contracts) (eval m (.ident "x")) s (.ok (big x)) s :=
    Runs.localValue rfl
  have right : Runs (guarded m contracts) (eval m (.lit (big 0))) s (.ok (big 0)) s := .done
  exact ⟨_,s,Runs.returnedError (.inl rfl)
    (Runs.eager read (fun _ => rfl) right (Bitwise.unsigned_error _ _)),rfl,rfl⟩

theorem checked : Verified m contracts :=
  ⟨(by intro bad; cases bad),(by decide +kernel),
    .cons restored (.cons halved (.cons rejected .nil))⟩

end UserProof
