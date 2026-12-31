namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def requested : List JsProof.Values.Text :=
  [JsProof.Objects.FunctionSurface.ascii "1",
   JsProof.Objects.FunctionSurface.ascii "arguments",
   JsProof.Objects.FunctionSurface.ascii "p = 2",
   JsProof.Objects.FunctionSurface.ascii "p = 2",
   JsProof.Objects.FunctionSurface.ascii "arguments[0] = 17",
   JsProof.Objects.FunctionSurface.ascii "arguments[0] = 17",
   JsProof.Objects.FunctionSurface.ascii "1",
   JsProof.Objects.FunctionSurface.ascii "arguments",
   JsProof.Objects.FunctionSurface.ascii "p = 2",
   JsProof.Objects.FunctionSurface.ascii "p = 2",
   JsProof.Objects.FunctionSurface.ascii "arguments[0] = 17",
   JsProof.Objects.FunctionSurface.ascii "arguments[0] = 17",
   JsProof.Objects.FunctionSurface.ascii "code = 17; arguments",
   JsProof.Objects.FunctionSurface.ascii "arguments[0] = 17; arguments",
   JsProof.Objects.FunctionSurface.ascii "arguments[0] = 17; code"]

theorem bind : raw = header ++ body := regExpFragmentBind% "Case0"
theorem comment : headerOK header = true := by kernel_rfl
theorem proved : ArgumentIsolation.Certified false (script false raw) requested :=
  argumentIsolationSnapshot% "Case0" raw header body requested bind comment

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
