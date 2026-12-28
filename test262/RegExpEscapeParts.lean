namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : List RegExpEscapeParts.Block := regExpEscapePartsSnapshot% "Case0.body"
def part (n : Nat) := (proposal.drop n).headD ⟨⟨"",0,0,[]⟩,[],[]⟩
def env0 : RegExpEscape.Env := []

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl

theorem valid0 : (part 0).Valid env0 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env1 := (part 0).next env0
theorem valid1 : (part 1).Valid env1 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env2 := (part 1).next env1
theorem valid2 : (part 2).Valid env2 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env3 := (part 2).next env2
theorem valid3 : (part 3).Valid env3 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env4 := (part 3).next env3
theorem valid4 : (part 4).Valid env4 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env5 := (part 4).next env4
theorem valid5 : (part 5).Valid env5 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env6 := (part 5).next env5
theorem valid6 : (part 6).Valid env6 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env7 := (part 6).next env6
theorem valid7 : (part 7).Valid env7 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env8 := (part 7).next env7
theorem valid8 : (part 8).Valid env8 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env9 := (part 8).next env8
theorem valid9 : (part 9).Valid env9 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env10 := (part 9).next env9
theorem valid10 : (part 10).Valid env10 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env11 := (part 10).next env10
theorem valid11 : (part 11).Valid env11 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env12 := (part 11).next env11
theorem valid12 : (part 12).Valid env12 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env13 := (part 12).next env12
theorem valid13 : (part 13).Valid env13 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env14 := (part 13).next env13
theorem valid14 : (part 14).Valid env14 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env15 := (part 14).next env14
theorem valid15 : (part 15).Valid env15 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env16 := (part 15).next env15
theorem valid16 : (part 16).Valid env16 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env17 := (part 16).next env16
theorem valid17 : (part 17).Valid env17 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env18 := (part 17).next env17
theorem valid18 : (part 18).Valid env18 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env19 := (part 18).next env18
theorem valid19 : (part 19).Valid env19 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env20 := (part 19).next env19
theorem valid20 : (part 20).Valid env20 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env21 := (part 20).next env20
theorem valid21 : (part 21).Valid env21 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env22 := (part 21).next env21
theorem valid22 : (part 22).Valid env22 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env23 := (part 22).next env22
theorem valid23 : (part 23).Valid env23 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env24 := (part 23).next env23
theorem valid24 : (part 24).Valid env24 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env25 := (part 24).next env24
theorem valid25 : (part 25).Valid env25 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env26 := (part 25).next env25
theorem valid26 : (part 26).Valid env26 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def env27 := (part 26).next env26
theorem valid27 : (part 27).Valid env27 :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩
def pieces := [part 0,part 1,part 2,part 3,part 4,part 5,part 6,part 7,part 8,part 9,part 10,part 11,part 12,part 13,part 14,part 15,part 16,part 17,part 18,part 19,part 20,part 21,part 22,part 23,part 24,part 25,part 26,part 27]
theorem chain : RegExpEscapeParts.Chain 0 [] pieces := by
  refine .next (by kernel_rfl) valid0 ?_
  refine .next (by kernel_rfl) valid1 ?_
  refine .next (by kernel_rfl) valid2 ?_
  refine .next (by kernel_rfl) valid3 ?_
  refine .next (by kernel_rfl) valid4 ?_
  refine .next (by kernel_rfl) valid5 ?_
  refine .next (by kernel_rfl) valid6 ?_
  refine .next (by kernel_rfl) valid7 ?_
  refine .next (by kernel_rfl) valid8 ?_
  refine .next (by kernel_rfl) valid9 ?_
  refine .next (by kernel_rfl) valid10 ?_
  refine .next (by kernel_rfl) valid11 ?_
  refine .next (by kernel_rfl) valid12 ?_
  refine .next (by kernel_rfl) valid13 ?_
  refine .next (by kernel_rfl) valid14 ?_
  refine .next (by kernel_rfl) valid15 ?_
  refine .next (by kernel_rfl) valid16 ?_
  refine .next (by kernel_rfl) valid17 ?_
  refine .next (by kernel_rfl) valid18 ?_
  refine .next (by kernel_rfl) valid19 ?_
  refine .next (by kernel_rfl) valid20 ?_
  refine .next (by kernel_rfl) valid21 ?_
  refine .next (by kernel_rfl) valid22 ?_
  refine .next (by kernel_rfl) valid23 ?_
  refine .next (by kernel_rfl) valid24 ?_
  refine .next (by kernel_rfl) valid25 ?_
  refine .next (by kernel_rfl) valid26 ?_
  refine .next (by kernel_rfl) valid27 ?_
  exact .empty

theorem spelling : body = RegExpModifierParts.join
    ((pieces.map RegExpEscapeParts.Block.source).map RegExpModifierParts.Slice.text) :=
  by kernel_rfl
theorem parsed : RegExpEscape.parse
    (RegExpModifierParts.tokens (pieces.map RegExpEscapeParts.Block.source)) =
    some (RegExpEscapeParts.program pieces) := by kernel_rfl

theorem proved : ∀ strict, RegExpEscapeParts.Pass strict (script strict raw) :=
  fun strict => RegExpEscapeParts.pass_parts (strict := strict) bind comment spelling chain parsed

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
