!(import! &self mork)

!(bind! &colors (mork:new-space))
!(mork:add-atom &colors (color a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-one red))
!(mork:add-atom &colors (color a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-two yellow))
!(mork:add-atom &colors (color cherry red))
!(mork:dump! &colors "mm2_act_long_symbols.act")
