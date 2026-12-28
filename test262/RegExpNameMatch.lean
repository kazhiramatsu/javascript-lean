namespace Case0
open RegExpNameParts

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : RegExpNameParts.Slice × RegExpNameMatch.Header ×
    List RegExpNameParts.Block × List String := regExpNameMatchSnapshot% "Case0.body"
def declarations := proposal.1
def bindings := proposal.2.1
def part (i : Nat) := (proposal.2.2.1.drop i).headD ⟨⟨"",0,[]⟩,[],⟨[],[]⟩⟩
def span (i : Nat) := (proposal.2.2.2.drop i).headD ""
def blocks := [part 0,part 1,part 2,part 3,part 4,part 5,part 6,part 7,part 8,part 9,part 10,part 11,part 12,part 13,part 14,part 15,part 16,part 17,part 18]

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl

theorem opening : Opening declarations bindings :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl,by kernel_rfl⟩

theorem text20 : Spells [declarations.text,(part 0).source.text] (span 0) :=
  Spells.pair (Spells.single declarations.text) (Spells.single (part 0).source.text) (by kernel_rfl)
theorem text21 : Spells [(part 2).source.text,(part 3).source.text] (span 1) :=
  Spells.pair (Spells.single (part 2).source.text) (Spells.single (part 3).source.text) (by kernel_rfl)
theorem text22 : Spells [(part 1).source.text,(part 2).source.text,(part 3).source.text] (span 2) :=
  Spells.pair (Spells.single (part 1).source.text) text21 (by kernel_rfl)
theorem text23 : Spells [declarations.text,(part 0).source.text,(part 1).source.text,(part 2).source.text,(part 3).source.text] (span 3) :=
  Spells.pair text20 text22 (by kernel_rfl)
theorem text24 : Spells [(part 4).source.text,(part 5).source.text] (span 4) :=
  Spells.pair (Spells.single (part 4).source.text) (Spells.single (part 5).source.text) (by kernel_rfl)
theorem text25 : Spells [(part 7).source.text,(part 8).source.text] (span 5) :=
  Spells.pair (Spells.single (part 7).source.text) (Spells.single (part 8).source.text) (by kernel_rfl)
theorem text26 : Spells [(part 6).source.text,(part 7).source.text,(part 8).source.text] (span 6) :=
  Spells.pair (Spells.single (part 6).source.text) text25 (by kernel_rfl)
theorem text27 : Spells [(part 4).source.text,(part 5).source.text,(part 6).source.text,(part 7).source.text,(part 8).source.text] (span 7) :=
  Spells.pair text24 text26 (by kernel_rfl)
theorem text28 : Spells [declarations.text,(part 0).source.text,(part 1).source.text,(part 2).source.text,(part 3).source.text,(part 4).source.text,(part 5).source.text,(part 6).source.text,(part 7).source.text,(part 8).source.text] (span 8) :=
  Spells.pair text23 text27 (by kernel_rfl)
theorem text29 : Spells [(part 9).source.text,(part 10).source.text] (span 9) :=
  Spells.pair (Spells.single (part 9).source.text) (Spells.single (part 10).source.text) (by kernel_rfl)
theorem text30 : Spells [(part 12).source.text,(part 13).source.text] (span 10) :=
  Spells.pair (Spells.single (part 12).source.text) (Spells.single (part 13).source.text) (by kernel_rfl)
theorem text31 : Spells [(part 11).source.text,(part 12).source.text,(part 13).source.text] (span 11) :=
  Spells.pair (Spells.single (part 11).source.text) text30 (by kernel_rfl)
theorem text32 : Spells [(part 9).source.text,(part 10).source.text,(part 11).source.text,(part 12).source.text,(part 13).source.text] (span 12) :=
  Spells.pair text29 text31 (by kernel_rfl)
theorem text33 : Spells [(part 14).source.text,(part 15).source.text] (span 13) :=
  Spells.pair (Spells.single (part 14).source.text) (Spells.single (part 15).source.text) (by kernel_rfl)
theorem text34 : Spells [(part 17).source.text,(part 18).source.text] (span 14) :=
  Spells.pair (Spells.single (part 17).source.text) (Spells.single (part 18).source.text) (by kernel_rfl)
theorem text35 : Spells [(part 16).source.text,(part 17).source.text,(part 18).source.text] (span 15) :=
  Spells.pair (Spells.single (part 16).source.text) text34 (by kernel_rfl)
theorem text36 : Spells [(part 14).source.text,(part 15).source.text,(part 16).source.text,(part 17).source.text,(part 18).source.text] (span 16) :=
  Spells.pair text33 text35 (by kernel_rfl)
theorem text37 : Spells [(part 9).source.text,(part 10).source.text,(part 11).source.text,(part 12).source.text,(part 13).source.text,(part 14).source.text,(part 15).source.text,(part 16).source.text,(part 17).source.text,(part 18).source.text] (span 17) :=
  Spells.pair text32 text36 (by kernel_rfl)
theorem wholeText : Spells ((declarations :: blocks.map Block.source).map Slice.text) body :=
  Spells.pair text28 text37 (by kernel_rfl)

def world0 := start bindings
theorem part0 : Checked bindings world0 (part 0) :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
def world1 := extend world0 (part 0).change
theorem part1 : Checked bindings world1 (part 1) :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
def world2 := extend world1 (part 1).change
theorem part2 : Checked bindings world2 (part 2) :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
def world3 := extend world2 (part 2).change
theorem part3 : Checked bindings world3 (part 3) :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
def world4 := extend world3 (part 3).change
theorem part4 : Checked bindings world4 (part 4) :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
def world5 := extend world4 (part 4).change
theorem part5 : Checked bindings world5 (part 5) :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
def world6 := extend world5 (part 5).change
theorem part6 : Checked bindings world6 (part 6) :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
def world7 := extend world6 (part 6).change
theorem part7 : Checked bindings world7 (part 7) :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
def world8 := extend world7 (part 7).change
theorem part8 : Checked bindings world8 (part 8) :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
def world9 := extend world8 (part 8).change
theorem part9 : Checked bindings world9 (part 9) :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
def world10 := extend world9 (part 9).change
theorem part10 : Checked bindings world10 (part 10) :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
def world11 := extend world10 (part 10).change
theorem part11 : Checked bindings world11 (part 11) :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
def world12 := extend world11 (part 11).change
theorem part12 : Checked bindings world12 (part 12) :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
def world13 := extend world12 (part 12).change
theorem part13 : Checked bindings world13 (part 13) :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
def world14 := extend world13 (part 13).change
theorem part14 : Checked bindings world14 (part 14) :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
def world15 := extend world14 (part 14).change
theorem part15 : Checked bindings world15 (part 15) :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
def world16 := extend world15 (part 15).change
theorem part16 : Checked bindings world16 (part 16) :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
def world17 := extend world16 (part 16).change
theorem part17 : Checked bindings world17 (part 17) :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
def world18 := extend world17 (part 17).change
theorem part18 : Checked bindings world18 (part 18) :=
  ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

theorem chain : Chain bindings (start bindings) blocks := by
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
  refine .next part15 ?_
  refine .next part16 ?_
  refine .next part17 ?_
  refine .next part18 ?_
  exact .done

theorem proved : ∀ strict, RegExpNameParts.Pass strict (script strict raw) :=
  fun strict => RegExpNameParts.pass_parts (strict := strict) bind comment wholeText
    opening chain (by kernel_rfl)

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
