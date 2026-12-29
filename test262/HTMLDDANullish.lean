namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : List HTMLDDANullish.Piece := htmlDDANullishSnapshot% "Case0.body"
def part (n : Nat) : HTMLDDANullish.Piece :=
  (proposal.drop n).headD ⟨"",[],.helpers⟩

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl

theorem lex0 : HTMLDDANullish.lexAll (part 0).text = some (part 0).tokens := by kernel_rfl
theorem parsed0 : HTMLDDANullish.parse .helpers (part 0).tokens = some (part 0).plan := by kernel_rfl
theorem accepted0 : HTMLDDANullish.check (part 0).plan = true := by kernel_rfl
theorem part0 : HTMLDDANullish.Segment .helpers (part 0) :=
  HTMLDDANullish.valid ⟨by kernel_rfl,lex0,parsed0,accepted0⟩

theorem lex1 : HTMLDDANullish.lexAll (part 1).text = some (part 1).tokens := by kernel_rfl
theorem parsed1 : HTMLDDANullish.parse .basicLoop (part 1).tokens = some (part 1).plan := by kernel_rfl
theorem accepted1 : HTMLDDANullish.check (part 1).plan = true := by kernel_rfl
theorem part1 : HTMLDDANullish.Segment .basicLoop (part 1) :=
  HTMLDDANullish.valid ⟨by kernel_rfl,lex1,parsed1,accepted1⟩

theorem lex2 : HTMLDDANullish.lexAll (part 2).text = some (part 2).tokens := by kernel_rfl
theorem parsed2 : HTMLDDANullish.parse .relations (part 2).tokens = some (part 2).plan := by kernel_rfl
theorem accepted2 : HTMLDDANullish.check (part 2).plan = true := by kernel_rfl
theorem part2 : HTMLDDANullish.Segment .relations (part 2) :=
  HTMLDDANullish.valid ⟨by kernel_rfl,lex2,parsed2,accepted2⟩

theorem lex3 : HTMLDDANullish.lexAll (part 3).text = some (part 3).tokens := by kernel_rfl
theorem parsed3 : HTMLDDANullish.parse .arithmetic (part 3).tokens = some (part 3).plan := by kernel_rfl
theorem accepted3 : HTMLDDANullish.check (part 3).plan = true := by kernel_rfl
theorem part3 : HTMLDDANullish.Segment .arithmetic (part 3) :=
  HTMLDDANullish.valid ⟨by kernel_rfl,lex3,parsed3,accepted3⟩

theorem lex4 : HTMLDDANullish.lexAll (part 4).text = some (part 4).tokens := by kernel_rfl
theorem parsed4 : HTMLDDANullish.parse .effects (part 4).tokens = some (part 4).plan := by kernel_rfl
theorem accepted4 : HTMLDDANullish.check (part 4).plan = true := by kernel_rfl
theorem part4 : HTMLDDANullish.Segment .effects (part 4) :=
  HTMLDDANullish.valid ⟨by kernel_rfl,lex4,parsed4,accepted4⟩

theorem lex5 : HTMLDDANullish.lexAll (part 5).text = some (part 5).tokens := by kernel_rfl
theorem parsed5 : HTMLDDANullish.parse .invalid (part 5).tokens = some (part 5).plan := by kernel_rfl
theorem accepted5 : HTMLDDANullish.check (part 5).plan = true := by kernel_rfl
theorem part5 : HTMLDDANullish.Segment .invalid (part 5) :=
  HTMLDDANullish.valid ⟨by kernel_rfl,lex5,parsed5,accepted5⟩

theorem lex6 : HTMLDDANullish.lexAll (part 6).text = some (part 6).tokens := by kernel_rfl
theorem parsed6 : HTMLDDANullish.parse .grouped (part 6).tokens = some (part 6).plan := by kernel_rfl
theorem accepted6 : HTMLDDANullish.check (part 6).plan = true := by kernel_rfl
theorem part6 : HTMLDDANullish.Segment .grouped (part 6) :=
  HTMLDDANullish.valid ⟨by kernel_rfl,lex6,parsed6,accepted6⟩

theorem lex7 : HTMLDDANullish.lexAll (part 7).text = some (part 7).tokens := by kernel_rfl
theorem parsed7 : HTMLDDANullish.parse .longValid (part 7).tokens = some (part 7).plan := by kernel_rfl
theorem accepted7 : HTMLDDANullish.check (part 7).plan = true := by kernel_rfl
theorem part7 : HTMLDDANullish.Segment .longValid (part 7) :=
  HTMLDDANullish.valid ⟨by kernel_rfl,lex7,parsed7,accepted7⟩

theorem lex8 : HTMLDDANullish.lexAll (part 8).text = some (part 8).tokens := by kernel_rfl
theorem parsed8 : HTMLDDANullish.parse .longAfter (part 8).tokens = some (part 8).plan := by kernel_rfl
theorem accepted8 : HTMLDDANullish.check (part 8).plan = true := by kernel_rfl
theorem part8 : HTMLDDANullish.Segment .longAfter (part 8) :=
  HTMLDDANullish.valid ⟨by kernel_rfl,lex8,parsed8,accepted8⟩

theorem lex9 : HTMLDDANullish.lexAll (part 9).text = some (part 9).tokens := by kernel_rfl
theorem parsed9 : HTMLDDANullish.parse .longBefore (part 9).tokens = some (part 9).plan := by kernel_rfl
theorem accepted9 : HTMLDDANullish.check (part 9).plan = true := by kernel_rfl
theorem part9 : HTMLDDANullish.Segment .longBefore (part 9) :=
  HTMLDDANullish.valid ⟨by kernel_rfl,lex9,parsed9,accepted9⟩

theorem lex10 : HTMLDDANullish.lexAll (part 10).text = some (part 10).tokens := by kernel_rfl
theorem parsed10 : HTMLDDANullish.parse .chains (part 10).tokens = some (part 10).plan := by kernel_rfl
theorem accepted10 : HTMLDDANullish.check (part 10).plan = true := by kernel_rfl
theorem part10 : HTMLDDANullish.Segment .chains (part 10) :=
  HTMLDDANullish.valid ⟨by kernel_rfl,lex10,parsed10,accepted10⟩

def pieces := [part 0,part 1,part 2,part 3,part 4,part 5,part 6,part 7,part 8,part 9,part 10]
theorem spelling : body = HTMLDDANullish.spelling pieces := by kernel_rfl

theorem complete : HTMLDDANullish.Covered HTMLDDANullish.roles pieces := by
  refine .next part0 ?_
  refine .next part1 ?_
  refine .next part2 ?_
  refine .next part3 ?_
  refine .next part4 ?_
  refine .next part5 ?_
  refine .next part6 ?_
  refine .next part7 ?_
  refine .next part8 ?_
  refine .next part9 ?_
  refine .next part10 ?_
  exact .endOfInput

theorem count : (HTMLDDANullish.sources pieces).length = 15 := by kernel_rfl

theorem proved : ∀ strict, HTMLDDANullish.Pass strict (script strict raw) :=
  HTMLDDANullish.pass bind comment spelling complete count

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
