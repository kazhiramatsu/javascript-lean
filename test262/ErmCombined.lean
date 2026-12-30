namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ErmCombined.Samples :=
  ermCombined% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ErmCombined.lex body = .ok proposal.tokens := by kernel_rfl
theorem parse : ErmCombined.parse proposal.tokens = some proposal.p := by kernel_rfl

theorem a : ErmCombined.block proposal.p.block ErmSync.realm = some proposal.a.world := by kernel_rfl
theorem b : ErmCombined.cycle proposal.p.counting proposal.a.world = some proposal.b.world := by kernel_rfl
theorem c : ErmCombined.cycle proposal.p.keys proposal.b.world = some proposal.c.world := by kernel_rfl
theorem d : ErmCombined.cycle proposal.p.elements proposal.c.world = some proposal.d.world := by kernel_rfl
theorem e : ErmCombined.body proposal.p.body proposal.d.world = some proposal.e.world := by kernel_rfl
theorem f : ErmCombined.generator proposal.p.generator proposal.e.world = some proposal.f.world := by kernel_rfl
theorem g : ErmCombined.staticBlock proposal.p.staticBody proposal.f.world = some proposal.g.world := by kernel_rfl
theorem i : ErmCombined.derivedBody proposal.p.base proposal.g.world = some proposal.i.world := by kernel_rfl
theorem t : ErmCombined.absent proposal.p.absent proposal.i.world = some proposal.t.world := by kernel_rfl
theorem evaluated : ErmCombined.approved proposal.p = true :=
  ErmCombined.checked proposal a b c d e f g i t
theorem proved : ∀ strict, ErmCombined.Pass strict (script strict raw) :=
  ErmCombined.verified bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
