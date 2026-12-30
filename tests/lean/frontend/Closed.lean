module
/-! A `module` sees only the types of many library definitions. The kernel still computes with the definitions. -/
def names : List String := ["Mettapedia", "a longer name with many characters in it, a longer name with many characters in it"]
example : "Mettapedia" ∈ names := by decide
example : "a longer name with many characters in it, a longer name with many characters in it" ∈ names := by decide
example : "a longer name" ∉ names := by decide
example : 12345678901234567890 * 98765432109876543210 = 1219326311370217952237463801111263526900 := by decide
