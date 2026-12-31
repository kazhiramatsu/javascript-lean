namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def p : DateDefaultRowsSnapshot := dateDefaultRowsSnapshot% "Case0.body"
def program := p.program
def tokens := p.tokens

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = (p.a ++ p.b) ++ (p.c ++ p.d) := by kernel_rfl
theorem wi : p.a.utf8ByteSize = p.i := by kernel_rfl
theorem wj : p.b.utf8ByteSize = p.j := by kernel_rfl
theorem wk : p.c.utf8ByteSize = p.k := by kernel_rfl
theorem wn : p.d.utf8ByteSize = p.n := by kernel_rfl
theorem first : StringLiteralScan.initial p.i p.a = p.x := by kernel_rfl
theorem second : StringLiteralScan.continuation p.i p.j p.b = p.y := by kernel_rfl
theorem third : StringLiteralScan.continuation (p.i+p.j) p.k p.c = p.z := by kernel_rfl
theorem fourth : StringLiteralScan.continuation (p.i+p.j+p.k) p.n p.d = p.w := by kernel_rfl
theorem joined : DateDefaultRows.stitch p.x p.y p.z p.w = .ok tokens := by kernel_rfl
theorem lex : DateDefaultRows.lexFour p.a p.b p.c p.d body = .ok tokens :=
  DateDefaultRows.lexed splitText wi wj wk wn first second third fourth joined
theorem parse : DateDefaultRows.parse tokens = some program := by kernel_rfl
theorem evaluated : DateDefaultRows.check program = true := by kernel_rfl
theorem proved : ∀ strict, DateDefaultRows.Pass strict (script strict raw) :=
  fun strict => DateDefaultRows.pass_cut (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
