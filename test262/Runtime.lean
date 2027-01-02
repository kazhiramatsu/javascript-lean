namespace Case0

def source := include_str "Case0.raw"

theorem sloppy : Runtime.Throws .sloppy source .EXPECTED := Runtime.sound (by kernel_rfl)
theorem strict : Runtime.Throws .strict source .EXPECTED := Runtime.sound (by kernel_rfl)
theorem raw : Runtime.Throws .raw source .EXPECTED := Runtime.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
def Executed (mode : Runtime.Mode) (err : Runtime.Error) : Prop :=
  ∀ (W Q R : Type) (sys : JsProof.Flow.System (Runtime.Outcome × W) Q R)
    (s : W) (before : Runtime.Outcome),
    ∃ h k, JsProof.Flow.Runs sys (RuntimeScript.program mode source k)
      (before,s) () (Runtime.abrupt h err,s)

open JsProof.JSCert.Registered in
theorem executed {mode : Runtime.Mode} {err : Runtime.Error} (ok : Runtime.Throws mode source err) :
    Executed mode err :=
  fun _ _ _ sys s before =>
    (RuntimeScript.throws_iff (sys := sys) (s := s) (a := before)).mp ok

theorem sloppyRun : Executed .sloppy .EXPECTED := executed sloppy
theorem strictRun : Executed .strict .EXPECTED := executed strict
theorem rawRun : Executed .raw .EXPECTED := executed raw

end Case0
#print axioms Case0.sloppy
#print axioms Case0.strict
#print axioms Case0.raw
#print axioms Case0.sloppyRun
#print axioms Case0.strictRun
#print axioms Case0.rawRun
#eval echo Case0.source
