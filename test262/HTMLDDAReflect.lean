namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : List HTMLDDAReflect.Piece := htmlDDAReflectSnapshot% "Case0.body"
def part (n : Nat) : HTMLDDAReflect.Piece :=
  (proposal.drop n).headD ⟨"",[],⟨.primitives,[]⟩⟩

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl

theorem lex0 : HTMLDDAReflect.lexAll (part 0).text = some (part 0).tokens := by kernel_rfl
theorem parsed0 : HTMLDDAReflect.parse .data (part 0).tokens = some (part 0).plan := by kernel_rfl
theorem accepted0 : HTMLDDAReflect.check (part 0).plan = true := by kernel_rfl
theorem part0 : HTMLDDAReflect.Segment .data (part 0) :=
  HTMLDDAReflect.valid ⟨by kernel_rfl,lex0,parsed0,accepted0⟩

theorem lex1 : HTMLDDAReflect.lexAll (part 1).text = some (part 1).tokens := by kernel_rfl
theorem parsed1 : HTMLDDAReflect.parse .resize (part 1).tokens = some (part 1).plan := by kernel_rfl
theorem accepted1 : HTMLDDAReflect.check (part 1).plan = true := by kernel_rfl
theorem part1 : HTMLDDAReflect.Segment .resize (part 1) :=
  HTMLDDAReflect.valid ⟨by kernel_rfl,lex1,parsed1,accepted1⟩

theorem lex2 : HTMLDDAReflect.lexAll (part 2).text = some (part 2).tokens := by kernel_rfl
theorem parsed2 : HTMLDDAReflect.parse .write (part 2).tokens = some (part 2).plan := by kernel_rfl
theorem accepted2 : HTMLDDAReflect.check (part 2).plan = true := by kernel_rfl
theorem part2 : HTMLDDAReflect.Segment .write (part 2) :=
  HTMLDDAReflect.valid ⟨by kernel_rfl,lex2,parsed2,accepted2⟩

theorem lex3 : HTMLDDAReflect.lexAll (part 3).text = some (part 3).tokens := by kernel_rfl
theorem parsed3 : HTMLDDAReflect.parse .attributes (part 3).tokens = some (part 3).plan := by kernel_rfl
theorem accepted3 : HTMLDDAReflect.check (part 3).plan = true := by kernel_rfl
theorem part3 : HTMLDDAReflect.Segment .attributes (part 3) :=
  HTMLDDAReflect.valid ⟨by kernel_rfl,lex3,parsed3,accepted3⟩

theorem lex4 : HTMLDDAReflect.lexAll (part 4).text = some (part 4).tokens := by kernel_rfl
theorem parsed4 : HTMLDDAReflect.parse .primitives (part 4).tokens = some (part 4).plan := by kernel_rfl
theorem accepted4 : HTMLDDAReflect.check (part 4).plan = true := by kernel_rfl
theorem part4 : HTMLDDAReflect.Segment .primitives (part 4) :=
  HTMLDDAReflect.valid ⟨by kernel_rfl,lex4,parsed4,accepted4⟩

theorem lex5 : HTMLDDAReflect.lexAll (part 5).text = some (part 5).tokens := by kernel_rfl
theorem parsed5 : HTMLDDAReflect.parse .extensions (part 5).tokens = some (part 5).plan := by kernel_rfl
theorem accepted5 : HTMLDDAReflect.check (part 5).plan = true := by kernel_rfl
theorem part5 : HTMLDDAReflect.Segment .extensions (part 5) :=
  HTMLDDAReflect.valid ⟨by kernel_rfl,lex5,parsed5,accepted5⟩

theorem lex6 : HTMLDDAReflect.lexAll (part 6).text = some (part 6).tokens := by kernel_rfl
theorem parsed6 : HTMLDDAReflect.parse .configure (part 6).tokens = some (part 6).plan := by kernel_rfl
theorem accepted6 : HTMLDDAReflect.check (part 6).plan = true := by kernel_rfl
theorem part6 : HTMLDDAReflect.Segment .configure (part 6) :=
  HTMLDDAReflect.valid ⟨by kernel_rfl,lex6,parsed6,accepted6⟩

theorem lex7 : HTMLDDAReflect.lexAll (part 7).text = some (part 7).tokens := by kernel_rfl
theorem parsed7 : HTMLDDAReflect.parse .enumerate (part 7).tokens = some (part 7).plan := by kernel_rfl
theorem accepted7 : HTMLDDAReflect.check (part 7).plan = true := by kernel_rfl
theorem part7 : HTMLDDAReflect.Segment .enumerate (part 7) :=
  HTMLDDAReflect.valid ⟨by kernel_rfl,lex7,parsed7,accepted7⟩

theorem lex8 : HTMLDDAReflect.lexAll (part 8).text = some (part 8).tokens := by kernel_rfl
theorem parsed8 : HTMLDDAReflect.parse .exchange (part 8).tokens = some (part 8).plan := by kernel_rfl
theorem accepted8 : HTMLDDAReflect.check (part 8).plan = true := by kernel_rfl
theorem part8 : HTMLDDAReflect.Segment .exchange (part 8) :=
  HTMLDDAReflect.valid ⟨by kernel_rfl,lex8,parsed8,accepted8⟩

theorem lex9 : HTMLDDAReflect.lexAll (part 9).text = some (part 9).tokens := by kernel_rfl
theorem parsed9 : HTMLDDAReflect.parse .writable (part 9).tokens = some (part 9).plan := by kernel_rfl
theorem accepted9 : HTMLDDAReflect.check (part 9).plan = true := by kernel_rfl
theorem part9 : HTMLDDAReflect.Segment .writable (part 9) :=
  HTMLDDAReflect.valid ⟨by kernel_rfl,lex9,parsed9,accepted9⟩

theorem lex10 : HTMLDDAReflect.lexAll (part 10).text = some (part 10).tokens := by kernel_rfl
theorem parsed10 : HTMLDDAReflect.parse .numeric (part 10).tokens = some (part 10).plan := by kernel_rfl
theorem accepted10 : HTMLDDAReflect.check (part 10).plan = true := by kernel_rfl
theorem part10 : HTMLDDAReflect.Segment .numeric (part 10) :=
  HTMLDDAReflect.valid ⟨by kernel_rfl,lex10,parsed10,accepted10⟩

theorem lex11 : HTMLDDAReflect.lexAll (part 11).text = some (part 11).tokens := by kernel_rfl
theorem parsed11 : HTMLDDAReflect.parse .functions (part 11).tokens = some (part 11).plan := by kernel_rfl
theorem accepted11 : HTMLDDAReflect.check (part 11).plan = true := by kernel_rfl
theorem part11 : HTMLDDAReflect.Segment .functions (part 11) :=
  HTMLDDAReflect.valid ⟨by kernel_rfl,lex11,parsed11,accepted11⟩

theorem lex12 : HTMLDDAReflect.lexAll (part 12).text = some (part 12).tokens := by kernel_rfl
theorem parsed12 : HTMLDDAReflect.parse .results (part 12).tokens = some (part 12).plan := by kernel_rfl
theorem accepted12 : HTMLDDAReflect.check (part 12).plan = true := by kernel_rfl
theorem part12 : HTMLDDAReflect.Segment .results (part 12) :=
  HTMLDDAReflect.valid ⟨by kernel_rfl,lex12,parsed12,accepted12⟩

theorem lex13 : HTMLDDAReflect.lexAll (part 13).text = some (part 13).tokens := by kernel_rfl
theorem parsed13 : HTMLDDAReflect.parse .claim (part 13).tokens = some (part 13).plan := by kernel_rfl
theorem accepted13 : HTMLDDAReflect.check (part 13).plan = true := by kernel_rfl
theorem part13 : HTMLDDAReflect.Segment .claim (part 13) :=
  HTMLDDAReflect.valid ⟨by kernel_rfl,lex13,parsed13,accepted13⟩

theorem lex14 : HTMLDDAReflect.lexAll (part 14).text = some (part 14).tokens := by kernel_rfl
theorem parsed14 : HTMLDDAReflect.parse .coercion (part 14).tokens = some (part 14).plan := by kernel_rfl
theorem accepted14 : HTMLDDAReflect.check (part 14).plan = true := by kernel_rfl
theorem part14 : HTMLDDAReflect.Segment .coercion (part 14) :=
  HTMLDDAReflect.valid ⟨by kernel_rfl,lex14,parsed14,accepted14⟩

def pieces := [part 0,part 1,part 2,part 3,part 4,part 5,part 6,part 7,part 8,part 9,part 10,part 11,part 12,part 13,part 14]
theorem spelling : body = HTMLDDAReflect.spelling pieces := by kernel_rfl

theorem complete : HTMLDDAReflect.Covered HTMLDDAReflect.roles pieces := by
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
  refine .next part11 ?_
  refine .next part12 ?_
  refine .next part13 ?_
  refine .next part14 ?_
  exact .endOfInput

theorem proved : ∀ strict, HTMLDDAReflect.Pass strict (script strict raw) :=
  HTMLDDAReflect.pass bind comment spelling complete

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
