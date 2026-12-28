package main

import "fmt"

func count(limit int) int {
	composite := []bool{}
	for i := 0; i < limit; i++ {
		composite = append(composite, false)
	}
	found := 0
	for i := 2; i < limit; i++ {
		if !composite[i] {
			found++
			for j := i * i; j < limit; j += i {
				composite[j] = true
			}
		}
	}
	return found
}
func main() {
	total := 0
	for r := 0; r < 20; r++ {
		total += count(5000000)
	}
	fmt.Println(total)
}
